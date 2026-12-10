'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');
const http = require('http');
const crypto = require('crypto');
const express = require('express');
const { WebSocketServer, WebSocket } = require('ws');
const QRCode = require('qrcode');

const PORT = Number(process.env.PORT) || 3000;
const HOST = '0.0.0.0';
const MAX_PLAYERS = 100;
const MAX_NAME_LENGTH = 24;
const HEARTBEAT_MS = 25000;
const GET_READY_MS = 3000;

// ---------------------------------------------------------------------------
// Load & validate questions.json
// ---------------------------------------------------------------------------
function loadQuestions() {
  const filePath = path.join(__dirname, 'questions.json');
  const raw = fs.readFileSync(filePath, 'utf8');
  const data = JSON.parse(raw);

  if (!data || !Array.isArray(data.rounds) || data.rounds.length === 0) {
    throw new Error('questions.json must contain a non-empty "rounds" array.');
  }

  data.rounds.forEach((round, rIdx) => {
    if (!round.name || !Array.isArray(round.qs) || round.qs.length === 0) {
      throw new Error(`Round ${rIdx} is invalid or has no questions.`);
    }
    round.qs.forEach((q, qIdx) => {
      if (
        typeof q.q !== 'string' ||
        !Array.isArray(q.o) ||
        q.o.length < 2 ||
        q.o.length > 4 ||
        !Number.isInteger(q.a) ||
        q.a < 0 ||
        q.a >= q.o.length ||
        typeof q.s !== 'number' ||
        q.s <= 0
      ) {
        throw new Error(`Invalid question at round ${rIdx}, question ${qIdx}.`);
      }
      if (q.p === undefined) {
        q.p = 1000;
      }
    });
  });

  return data;
}

const quizData = loadQuestions();

// ---------------------------------------------------------------------------
// Detect LAN IPv4 with Wi-Fi priority
// ---------------------------------------------------------------------------
function detectLanIp() {
  const interfaces = os.networkInterfaces();
  const candidates = [];

  const virtualPattern =
    /vethernet|virtual|vmware|vbox|virtualbox|wsl|hyper-v|docker|podman|tailscale|zerotier|hamachi|bluetooth|loopback|nord|wireguard|openvpn|radmin|teredo|isatap|npcap|vpn/i;
  const wifiPattern = /wi-?fi|wlan|wireless|airport|wlp|wlx|en0/i;
  const ethernetPattern = /ethernet|eth\d|enp|eno|en\d|lan|local area/i;

  for (const [name, addrs] of Object.entries(interfaces)) {
    if (!Array.isArray(addrs)) continue;
    for (const addr of addrs) {
      const isIPv4 = addr.family === 'IPv4' || addr.family === 4;
      if (!isIPv4 || addr.internal) continue;
      if (addr.address.startsWith('169.254.')) continue;

      let score = 0;
      const isVirtual = virtualPattern.test(name);

      if (isVirtual) {
        score -= 100;
      } else if (wifiPattern.test(name)) {
        score += 100;
      } else if (ethernetPattern.test(name)) {
        score += 50;
      }

      if (addr.address.startsWith('192.168.')) {
        score += 30;
      } else if (addr.address.startsWith('10.')) {
        score += 20;
      } else if (/^172\.(1[6-9]|2\d|3[0-1])\./.test(addr.address)) {
        score += 10;
      }

      candidates.push({ name, address: addr.address, score });
    }
  }

  candidates.sort((a, b) => b.score - a.score);

  if (candidates.length > 0) {
    return { ip: candidates[0].address, interfaceName: candidates[0].name };
  }
  return { ip: '127.0.0.1', interfaceName: 'localhost' };
}

function generatePin() {
  return String(crypto.randomInt(1000, 10000));
}

function generateSessionId() {
  return crypto.randomBytes(8).toString('hex');
}

async function generateQrDataUrl(url) {
  return QRCode.toDataURL(url, {
    width: 420,
    margin: 2,
    errorCorrectionLevel: 'M',
    color: {
      dark: '#020712',
      light: '#ffffff',
    },
  });
}

// ---------------------------------------------------------------------------
// Authoritative Game State
// ---------------------------------------------------------------------------
const hostSockets = new Set();
const adminSockets = new Set();

const session = {
  sessionId: '',
  pin: '',
  lanIp: '127.0.0.1',
  interfaceName: 'localhost',
  playUrl: '',
  qrDataUrl: '',
  state: 'LOBBY', // LOBBY | GET_READY | QUESTION | REVEAL | LEADERBOARD | PODIUM
  selectedRoundIndex: 0,
  currentQuestionIndex: -1,
  getReadyEndTime: 0,
  questionStartTime: 0,
  questionEndTime: 0,
  questionDurationMs: 0,
  activeTimer: null,
  completedRounds: new Set(),
  players: new Map(), // playerId -> player object
  currentAnswers: new Map(), // playerId -> { option, answeredAt, elapsedMs, responseTimeSec, isCorrect, points }
  lastRevealCounts: [],
  lastFastestPlayer: null,
};

async function initSessionCredentials() {
  const net = detectLanIp();
  session.sessionId = generateSessionId();
  session.pin = generatePin();
  session.lanIp = net.ip;
  session.interfaceName = net.interfaceName;
  session.playUrl = `http://${session.lanIp}:${PORT}/play?pin=${session.pin}`;
  session.qrDataUrl = await generateQrDataUrl(session.playUrl);
}

function getCurrentRound() {
  return quizData.rounds[session.selectedRoundIndex] || quizData.rounds[0];
}

function getCurrentQuestion() {
  const round = getCurrentRound();
  if (!round || session.currentQuestionIndex < 0 || session.currentQuestionIndex >= round.qs.length) {
    return null;
  }
  return round.qs[session.currentQuestionIndex];
}

function clearActiveTimer() {
  if (session.activeTimer) {
    clearTimeout(session.activeTimer);
    session.activeTimer = null;
  }
}

function getSortedPlayers() {
  return Array.from(session.players.values()).sort((a, b) => {
    if (b.score !== a.score) return b.score - a.score;
    return a.joinedAt - b.joinedAt;
  });
}

function getPlayerRank(playerId) {
  const sorted = getSortedPlayers();
  let currentRank = 1;
  for (let i = 0; i < sorted.length; i++) {
    if (i > 0 && sorted[i].score < sorted[i - 1].score) {
      currentRank = i + 1;
    }
    if (sorted[i].id === playerId) {
      return currentRank;
    }
  }
  return sorted.length;
}

function countConnectedPlayers() {
  let count = 0;
  for (const player of session.players.values()) {
    if (player.connected) count++;
  }
  return count;
}

function sanitizeAndDeduplicateName(rawName) {
  const cleaned = String(rawName || '')
    .trim()
    .replace(/\s+/g, ' ');

  if (!cleaned) {
    return null;
  }

  const base = cleaned.slice(0, MAX_NAME_LENGTH).trim();
  if (!base) {
    return null;
  }

  const usedNames = new Set(
    Array.from(session.players.values()).map((p) => p.name.toLowerCase())
  );

  if (!usedNames.has(base.toLowerCase())) {
    return { name: base, deduplicated: false };
  }

  let suffix = 2;
  while (true) {
    const suffixText = ` ${suffix}`;
    const trimmedBase = base.slice(0, Math.max(1, MAX_NAME_LENGTH - suffixText.length)).trim();
    const candidate = `${trimmedBase}${suffixText}`;
    if (!usedNames.has(candidate.toLowerCase())) {
      return { name: candidate, deduplicated: true };
    }
    suffix++;
  }
}

function safeSend(ws, payload) {
  if (ws && ws.readyState === WebSocket.OPEN) {
    ws.send(JSON.stringify(payload));
  }
}

function getRoundsSummary() {
  return quizData.rounds.map((round, index) => ({
    index,
    name: round.name,
    questionCount: round.qs.length,
    completed: session.completedRounds.has(index),
  }));
}

function buildHostStatePayload(isAdmin = false) {
  const round = getCurrentRound();
  const question = getCurrentQuestion();
  const now = Date.now();
  const remainingMs =
    session.state === 'QUESTION'
      ? Math.max(0, session.questionEndTime - now)
      : session.state === 'GET_READY'
      ? Math.max(0, session.getReadyEndTime - now)
      : 0;

  const sorted = getSortedPlayers();
  const leaderboard = sorted.slice(0, 5).map((p, idx) => ({
    rank: idx + 1,
    id: p.id,
    name: p.name,
    score: p.score,
    lastPoints: p.lastPoints,
    lastResponseTimeSec: p.lastResponseTimeSec,
    connected: p.connected,
  }));

  const playersList = Array.from(session.players.values())
    .sort((a, b) => b.score - a.score || b.joinedAt - a.joinedAt)
    .map((p) => ({
      id: p.id,
      name: p.name,
      score: p.score,
      connected: p.connected,
    }));

  const payload = {
    type: isAdmin ? 'admin_state' : 'host_state',
    sessionId: session.sessionId,
    state: session.state,
    pin: session.pin,
    lanIp: session.lanIp,
    port: PORT,
    playUrl: session.playUrl,
    qrDataUrl: session.qrDataUrl,
    maxPlayers: MAX_PLAYERS,
    rounds: getRoundsSummary(),
    completedRounds: Array.from(session.completedRounds),
    selectedRoundIndex: session.selectedRoundIndex,
    roundName: round ? round.name : '',
    totalQuestions: round ? round.qs.length : 0,
    questionIndex: session.currentQuestionIndex,
    isLastQuestion: round ? session.currentQuestionIndex >= round.qs.length - 1 : true,
    playersCount: session.players.size,
    connectedPlayersCount: countConnectedPlayers(),
    players: playersList,
    answeredCount: session.currentAnswers.size,
    leaderboard,
    podium: sorted.slice(0, 3).map((p, idx) => ({
      place: idx + 1,
      id: p.id,
      name: p.name,
      score: p.score,
    })),
    runnersUp: sorted.slice(3, 5).map((p, idx) => ({
      place: idx + 4,
      id: p.id,
      name: p.name,
      score: p.score,
    })),
    serverTime: now,
  };

  if (session.state === 'GET_READY') {
    payload.getReady = {
      durationMs: GET_READY_MS,
      remainingMs,
    };
  }

  if (question && (session.state === 'QUESTION' || session.state === 'REVEAL')) {
    const maxPoints = question.p || 1000;
    payload.question = {
      text: question.q,
      options: question.o,
      durationSec: question.s,
      durationMs: session.questionDurationMs,
      remainingMs,
      maxPoints,
      isBonus: maxPoints > 1000,
    };
  }

  if (question && session.state === 'REVEAL') {
    payload.reveal = {
      correctIndex: question.a,
      explanation: question.e,
      counts: session.lastRevealCounts,
      totalAnswered: session.lastRevealCounts.reduce((acc, n) => acc + n, 0),
      fastestPlayer: session.lastFastestPlayer,
    };
  }

  if (session.state === 'REVEAL' || session.state === 'LEADERBOARD') {
    payload.fastestPlayer = session.lastFastestPlayer;
  }

  // Only Admin controller sees the upcoming/live answer key — NEVER sent to projector or players
  if (isAdmin && question && (session.state === 'QUESTION' || session.state === 'GET_READY')) {
    payload.adminPreview = {
      correctIndex: question.a,
      correctText: question.o[question.a],
      explanation: question.e,
    };
  }

  return payload;
}

function buildPlayerStatePayload(player) {
  const round = getCurrentRound();
  const question = getCurrentQuestion();
  const now = Date.now();
  const remainingMs =
    session.state === 'QUESTION'
      ? Math.max(0, session.questionEndTime - now)
      : session.state === 'GET_READY'
      ? Math.max(0, session.getReadyEndTime - now)
      : 0;

  const rank = getPlayerRank(player.id);
  const answerRecord = session.currentAnswers.get(player.id);

  const payload = {
    type: 'player_state',
    sessionId: session.sessionId,
    pin: session.pin,
    state: session.state,
    player: {
      id: player.id,
      name: player.name,
      score: player.score,
      rank,
    },
    totalPlayers: session.players.size,
    roundIndex: session.selectedRoundIndex,
    roundName: round ? round.name : '',
    questionIndex: session.currentQuestionIndex,
    totalQuestions: round ? round.qs.length : 0,
    serverTime: now,
  };

  if (session.state === 'GET_READY') {
    payload.getReady = {
      durationMs: GET_READY_MS,
      remainingMs,
    };
  }

  if (session.state === 'QUESTION' && question) {
    const maxPoints = question.p || 1000;
    payload.question = {
      optionsCount: question.o.length,
      optionLabels: question.o.length === 2 ? question.o : null,
      durationMs: session.questionDurationMs,
      remainingMs,
      maxPoints,
      isBonus: maxPoints > 1000,
      hasAnswered: Boolean(answerRecord),
      selectedOption: answerRecord ? answerRecord.option : null,
    };
  }

  if (session.state === 'REVEAL' && question) {
    payload.result = {
      didAnswer: player.lastAnswer !== null,
      selectedOption: player.lastAnswer,
      correctOption: question.a,
      correctLabel: question.o[question.a],
      isCorrect: player.lastAnswer === question.a,
      pointsEarned: player.lastPoints,
      responseTimeSec: player.lastResponseTimeSec,
      totalScore: player.score,
      rank,
      totalPlayers: session.players.size,
      explanation: question.e,
    };
  }

  if (session.state === 'PODIUM') {
    const sorted = getSortedPlayers();
    const placeIdx = sorted.findIndex((p) => p.id === player.id);
    payload.podium = {
      place: placeIdx >= 0 ? placeIdx + 1 : rank,
      totalPlayers: sorted.length,
      totalScore: player.score,
    };
  }

  return payload;
}

function broadcastHostsAndAdmins(customEvent) {
  if (customEvent) {
    for (const ws of hostSockets) safeSend(ws, customEvent);
    for (const ws of adminSockets) safeSend(ws, customEvent);
    return;
  }

  if (hostSockets.size > 0) {
    const hostPayload = buildHostStatePayload(false);
    for (const ws of hostSockets) safeSend(ws, hostPayload);
  }
  if (adminSockets.size > 0) {
    const adminPayload = buildHostStatePayload(true);
    for (const ws of adminSockets) safeSend(ws, adminPayload);
  }
}

function broadcastAllPlayers() {
  for (const player of session.players.values()) {
    if (player.connected && player.ws) {
      safeSend(player.ws, buildPlayerStatePayload(player));
    }
  }
}

function broadcastAll() {
  broadcastHostsAndAdmins();
  broadcastAllPlayers();
}

// ---------------------------------------------------------------------------
// Game Transitions (Server-Authoritative)
// ---------------------------------------------------------------------------
function launchChapter(roundIndex, options = {}) {
  const idx = Number.isInteger(roundIndex) ? roundIndex : session.selectedRoundIndex;
  if (idx < 0 || idx >= quizData.rounds.length) return;

  clearActiveTimer();

  if (options.resetScores) {
    for (const player of session.players.values()) {
      player.score = 0;
      player.lastPoints = 0;
      player.lastAnswer = null;
      player.lastResponseTimeSec = null;
    }
  }

  session.selectedRoundIndex = idx;
  session.currentQuestionIndex = 0;
  session.currentAnswers.clear();
  session.lastRevealCounts = [];
  session.lastFastestPlayer = null;

  if (options.skipCountdown) {
    startQuestion(0);
    return;
  }

  // Kahoot-style "Get Ready!" 3-2-1 countdown broadcast instantly to everyone
  session.state = 'GET_READY';
  session.getReadyEndTime = Date.now() + GET_READY_MS;
  session.activeTimer = setTimeout(() => {
    startQuestion(0);
  }, GET_READY_MS);

  broadcastAll();
}

function startQuestion(questionIndex) {
  const round = getCurrentRound();
  if (!round || questionIndex < 0 || questionIndex >= round.qs.length) {
    return;
  }

  clearActiveTimer();

  const question = round.qs[questionIndex];
  session.state = 'QUESTION';
  session.currentQuestionIndex = questionIndex;
  session.currentAnswers.clear();
  session.lastRevealCounts = Array(question.o.length).fill(0);
  session.lastFastestPlayer = null;

  for (const player of session.players.values()) {
    player.lastPoints = 0;
    player.lastAnswer = null;
    player.lastResponseTimeSec = null;
  }

  const now = Date.now();
  session.questionDurationMs = Math.round(question.s * 1000);
  session.questionStartTime = now;
  session.questionEndTime = now + session.questionDurationMs;

  session.activeTimer = setTimeout(() => {
    revealCurrentQuestion();
  }, session.questionDurationMs);

  broadcastAll();
}

function revealCurrentQuestion() {
  if (session.state !== 'QUESTION') return;

  clearActiveTimer();
  const question = getCurrentQuestion();
  if (!question) return;

  session.state = 'REVEAL';

  const counts = Array(question.o.length).fill(0);
  let fastest = null;

  for (const player of session.players.values()) {
    const ans = session.currentAnswers.get(player.id);
    if (ans && ans.option >= 0 && ans.option < counts.length) {
      counts[ans.option]++;
      player.lastAnswer = ans.option;
      player.lastPoints = ans.points;
      player.lastResponseTimeSec = ans.responseTimeSec;
      player.score += ans.points;

      if (
        ans.isCorrect &&
        (!fastest ||
          ans.elapsedMs < fastest.ans.elapsedMs ||
          (ans.elapsedMs === fastest.ans.elapsedMs && ans.answeredAt < fastest.ans.answeredAt))
      ) {
        fastest = { player, ans };
      }
    } else {
      player.lastAnswer = null;
      player.lastPoints = 0;
      player.lastResponseTimeSec = null;
    }
  }

  session.lastRevealCounts = counts;
  session.lastFastestPlayer = fastest
    ? {
        id: fastest.player.id,
        name: fastest.player.name,
        responseTimeSec: fastest.ans.responseTimeSec,
        pointsEarned: fastest.ans.points,
      }
    : null;
  broadcastAll();
}

function handleControllerAdvance() {
  const round = getCurrentRound();
  if (!round) return;

  if (session.state === 'GET_READY') {
    startQuestion(0);
    return;
  }

  if (session.state === 'QUESTION') {
    revealCurrentQuestion();
    return;
  }

  if (session.state === 'REVEAL') {
    const isLast = session.currentQuestionIndex >= round.qs.length - 1;
    if (isLast) {
      session.completedRounds.add(session.selectedRoundIndex);
      session.state = 'PODIUM';
      broadcastAll();
    } else {
      session.state = 'LEADERBOARD';
      broadcastAll();
    }
    return;
  }

  if (session.state === 'LEADERBOARD') {
    const nextIdx = session.currentQuestionIndex + 1;
    if (nextIdx < round.qs.length) {
      startQuestion(nextIdx);
    } else {
      session.completedRounds.add(session.selectedRoundIndex);
      session.state = 'PODIUM';
      broadcastAll();
    }
  }
}

function handleReturnToLobby(options = {}) {
  clearActiveTimer();
  session.state = 'LOBBY';
  session.currentQuestionIndex = -1;
  session.currentAnswers.clear();
  session.lastRevealCounts = [];
  session.lastFastestPlayer = null;

  if (options.resetScores) {
    session.completedRounds.clear();
    for (const player of session.players.values()) {
      player.score = 0;
      player.lastPoints = 0;
      player.lastAnswer = null;
      player.lastResponseTimeSec = null;
    }
  }

  if (options.advanceRoundSelection) {
    session.selectedRoundIndex = (session.selectedRoundIndex + 1) % quizData.rounds.length;
  }

  broadcastAll();
}

function handleResetScoresOnly() {
  session.completedRounds.clear();
  session.lastFastestPlayer = null;
  for (const player of session.players.values()) {
    player.score = 0;
    player.lastPoints = 0;
    player.lastAnswer = null;
    player.lastResponseTimeSec = null;
  }
  broadcastAll();
}

async function handleResetAll() {
  clearActiveTimer();

  const oldSockets = [];
  for (const player of session.players.values()) {
    if (player.ws) {
      oldSockets.push(player.ws);
      player.ws = null;
    }
  }

  session.players.clear();
  session.currentAnswers.clear();
  session.completedRounds.clear();
  session.lastRevealCounts = [];
  session.lastFastestPlayer = null;
  session.state = 'LOBBY';
  session.selectedRoundIndex = 0;
  session.currentQuestionIndex = -1;

  await initSessionCredentials();

  for (const ws of oldSockets) {
    ws.playerId = null;
    safeSend(ws, {
      type: 'session_reset',
      message: 'Session was reset by the host. Scan the new QR code or enter the new PIN to join.',
    });
  }

  broadcastHostsAndAdmins();
}

// ---------------------------------------------------------------------------
// Player Handlers
// ---------------------------------------------------------------------------
function handlePlayerJoin(ws, msg) {
  const submittedPin = String(msg.pin || '').trim();
  if (submittedPin !== session.pin) {
    safeSend(ws, {
      type: 'join_error',
      code: 'INVALID_PIN',
      message: 'Incorrect Room PIN. Check the 4-digit code shown on the screen.',
    });
    return;
  }

  if (session.players.size >= MAX_PLAYERS) {
    safeSend(ws, {
      type: 'join_error',
      code: 'ROOM_FULL',
      message: `Sorry, the room is full (max ${MAX_PLAYERS} players).`,
    });
    return;
  }

  const nameResult = sanitizeAndDeduplicateName(msg.name);
  if (!nameResult) {
    safeSend(ws, {
      type: 'join_error',
      code: 'EMPTY_NAME',
      message: 'Please enter your name first.',
    });
    return;
  }

  if (ws.playerId && session.players.has(ws.playerId)) {
    const prev = session.players.get(ws.playerId);
    if (prev.ws === ws) {
      prev.ws = null;
      prev.connected = false;
    }
  }

  const playerId = crypto.randomBytes(12).toString('hex');
  const player = {
    id: playerId,
    name: nameResult.name,
    score: 0,
    lastPoints: 0,
    lastAnswer: null,
    lastResponseTimeSec: null,
    connected: true,
    joinedAt: Date.now(),
    ws,
  };

  session.players.set(playerId, player);
  ws.role = 'player';
  ws.playerId = playerId;

  safeSend(ws, {
    type: 'join_success',
    sessionId: session.sessionId,
    pin: session.pin,
    playerId: player.id,
    name: player.name,
    deduplicated: nameResult.deduplicated,
  });

  safeSend(ws, buildPlayerStatePayload(player));
  broadcastHostsAndAdmins();
}

function handlePlayerReconnect(ws, msg) {
  const playerId = String(msg.playerId || '').trim();
  const pin = String(msg.pin || '').trim();
  const sessionId = String(msg.sessionId || '').trim();

  if (
    !playerId ||
    pin !== session.pin ||
    (sessionId && sessionId !== session.sessionId) ||
    !session.players.has(playerId)
  ) {
    safeSend(ws, {
      type: 'reconnect_failed',
      message: 'Previous session ended. Please join as a new player.',
    });
    return;
  }

  const player = session.players.get(playerId);

  if (player.ws && player.ws !== ws) {
    const oldWs = player.ws;
    player.ws = null;
    try {
      oldWs.close(4001, 'Reconnected from another connection');
    } catch (_) {
      // ignore
    }
  }

  player.ws = ws;
  player.connected = true;
  ws.role = 'player';
  ws.playerId = playerId;

  safeSend(ws, {
    type: 'reconnect_success',
    sessionId: session.sessionId,
    pin: session.pin,
    playerId: player.id,
    name: player.name,
  });

  safeSend(ws, buildPlayerStatePayload(player));
  broadcastHostsAndAdmins();
}

function handlePlayerAnswer(ws, msg) {
  const now = Date.now();

  if (ws.role !== 'player' || !ws.playerId || !session.players.has(ws.playerId)) {
    safeSend(ws, {
      type: 'answer_rejected',
      reason: 'not_joined',
      message: 'Session not recognized. Please rejoin.',
    });
    return;
  }

  if (session.state !== 'QUESTION' || now > session.questionEndTime) {
    safeSend(ws, {
      type: 'answer_rejected',
      reason: 'time_up',
      message: "Time's up! Your answer was not counted.",
    });
    return;
  }

  const player = session.players.get(ws.playerId);

  if (session.currentAnswers.has(player.id)) {
    safeSend(ws, {
      type: 'answer_rejected',
      reason: 'already_answered',
      message: 'You already submitted an answer for this question.',
    });
    return;
  }

  const question = getCurrentQuestion();
  if (!question) return;

  const option = Number(msg.option);
  if (!Number.isInteger(option) || option < 0 || option >= question.o.length) {
    safeSend(ws, {
      type: 'answer_rejected',
      reason: 'invalid_option',
      message: 'Invalid option selected.',
    });
    return;
  }

  const totalMs = Math.max(1, session.questionDurationMs);
  const elapsedMs = Math.max(0, Math.min(totalMs, now - session.questionStartTime));
  const responseTimeSec = Math.round((elapsedMs / 1000) * 10) / 10;
  const isCorrect = option === question.a;
  const multiplier = (question.p || 1000) / 1000;
  const basePoints = Math.max(500, Math.round(1000 * (1 - (elapsedMs / totalMs) * 0.5)));
  const points = isCorrect ? Math.round(basePoints * multiplier) : 0;

  session.currentAnswers.set(player.id, {
    option,
    answeredAt: now,
    elapsedMs,
    responseTimeSec,
    isCorrect,
    points,
  });

  safeSend(ws, {
    type: 'answer_ack',
    option,
    questionIndex: session.currentQuestionIndex,
  });

  broadcastHostsAndAdmins({
    type: 'answer_count',
    answeredCount: session.currentAnswers.size,
    playersCount: session.players.size,
    connectedPlayersCount: countConnectedPlayers(),
  });
}

function isController(ws) {
  return ws.role === 'host' || ws.role === 'admin';
}

// ---------------------------------------------------------------------------
// Express App & HTTP + WebSocket Server
// ---------------------------------------------------------------------------
const app = express();
const publicDir = path.join(__dirname, 'public');

app.use(express.static(publicDir, { extensions: ['html'] }));

app.get('/', (req, res) => {
  const qs = req.url.includes('?') ? req.url.slice(req.url.indexOf('?')) : '';
  res.redirect(`/play${qs}`);
});

app.get('/host', (_req, res) => {
  res.sendFile(path.join(publicDir, 'host.html'));
});

app.get('/admin', (_req, res) => {
  res.sendFile(path.join(publicDir, 'admin.html'));
});

app.get('/play', (_req, res) => {
  res.sendFile(path.join(publicDir, 'play.html'));
});

app.get('/api/health', (_req, res) => {
  res.json({
    ok: true,
    state: session.state,
    playersCount: session.players.size,
    connectedPlayersCount: countConnectedPlayers(),
    roundsCount: quizData.rounds.length,
  });
});

const server = http.createServer(app);
const wss = new WebSocketServer({ server });

wss.on('connection', (ws) => {
  ws.isAlive = true;
  ws.role = null;
  ws.playerId = null;

  ws.on('pong', () => {
    ws.isAlive = true;
  });

  ws.on('message', async (raw) => {
    let msg;
    try {
      msg = JSON.parse(raw.toString());
    } catch (_) {
      return;
    }

    if (!msg || typeof msg.type !== 'string') return;

    switch (msg.type) {
      case 'host_connect': {
        ws.role = 'host';
        hostSockets.add(ws);
        safeSend(ws, buildHostStatePayload(false));
        break;
      }

      case 'admin_connect': {
        ws.role = 'admin';
        adminSockets.add(ws);
        safeSend(ws, buildHostStatePayload(true));
        break;
      }

      case 'host_select_round': {
        if (!isController(ws) || session.state !== 'LOBBY') return;
        const idx = Number(msg.roundIndex);
        if (Number.isInteger(idx) && idx >= 0 && idx < quizData.rounds.length) {
          session.selectedRoundIndex = idx;
          broadcastHostsAndAdmins();
        }
        break;
      }

      case 'host_start_round':
      case 'admin_start_chapter': {
        if (!isController(ws)) return;
        const idx =
          msg.roundIndex !== undefined ? Number(msg.roundIndex) : session.selectedRoundIndex;
        if (!Number.isInteger(idx) || idx < 0 || idx >= quizData.rounds.length) return;
        launchChapter(idx, {
          resetScores: Boolean(msg.resetScores),
          skipCountdown: Boolean(msg.skipCountdown),
        });
        break;
      }

      case 'host_next': {
        if (!isController(ws)) return;
        handleControllerAdvance();
        break;
      }

      case 'host_return_lobby': {
        if (!isController(ws)) return;
        handleReturnToLobby({
          resetScores: Boolean(msg.resetScores),
          advanceRoundSelection: Boolean(msg.advanceRoundSelection),
        });
        break;
      }

      case 'host_new_round_same_players': {
        if (!isController(ws)) return;
        handleReturnToLobby({
          resetScores: msg.resetScores !== undefined ? Boolean(msg.resetScores) : false,
          advanceRoundSelection: true,
        });
        break;
      }

      case 'host_reset_scores': {
        if (!isController(ws)) return;
        handleResetScoresOnly();
        break;
      }

      case 'host_reset_all': {
        if (!isController(ws)) return;
        await handleResetAll();
        break;
      }

      case 'player_join': {
        handlePlayerJoin(ws, msg);
        break;
      }

      case 'player_reconnect': {
        handlePlayerReconnect(ws, msg);
        break;
      }

      case 'submit_answer': {
        handlePlayerAnswer(ws, msg);
        break;
      }

      default:
        break;
    }
  });

  ws.on('close', () => {
    if (ws.role === 'host') {
      hostSockets.delete(ws);
    } else if (ws.role === 'admin') {
      adminSockets.delete(ws);
    } else if (ws.role === 'player' && ws.playerId) {
      const player = session.players.get(ws.playerId);
      if (player && player.ws === ws) {
        player.connected = false;
        player.ws = null;
        broadcastHostsAndAdmins();
      }
    }
  });

  ws.on('error', () => {
    // Handled via close
  });
});

const heartbeatInterval = setInterval(() => {
  for (const ws of wss.clients) {
    if (!ws.isAlive) {
      ws.terminate();
      continue;
    }
    ws.isAlive = false;
    ws.ping();
  }
}, HEARTBEAT_MS);

wss.on('close', () => {
  clearInterval(heartbeatInterval);
});

// ---------------------------------------------------------------------------
// Start Server
// ---------------------------------------------------------------------------
async function bootstrap() {
  await initSessionCredentials();

  server.listen(PORT, HOST, () => {
    console.log('\n============================================================');
    console.log('  Behind The Intelligence — Live Challenge Server Running!');
    console.log('============================================================');
    console.log(`  Network Interface : ${session.interfaceName}`);
    console.log(`  LAN IPv4          : ${session.lanIp}`);
    console.log(`  Session PIN       : ${session.pin}`);
    console.log(`  Projector (/host) : http://localhost:${PORT}/host`);
    console.log(`  Admin (/admin)    : http://localhost:${PORT}/admin`);
    console.log(`  Admin (LAN Phone) : http://${session.lanIp}:${PORT}/admin`);
    console.log(`  Players Join URL  : ${session.playUrl}`);
    console.log(`  Loaded Chapters   : ${quizData.rounds.length}`);
    console.log('============================================================\n');
  });
}

bootstrap().catch((err) => {
  console.error('Failed to start server:', err);
  process.exit(1);
});
