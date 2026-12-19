'use strict';
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { WebSocketServer } = require('ws');
const { DatabaseSync } = require('node:sqlite'); // banco embutido no Node (não precisa compilar)

/* ---------- Configuração das regras (ajuste para outra variante) ---------- */
const CFG = {
  handSize: 9,      // cartas por jogador
  melds: 3,         // jogos necessários para bater
  meldSize: 3,      // cartas por jogo
  decks: 1,         // baralhos usados
  winPoints: 10,    // pontos do vencedor da rodada
  lossPenalty: 0,   // pontos descontados de quem perdeu
  defaultDir: -1,   // -1 anti-horário, 1 horário
  wild: true,       // usa carta curinga
  wildOffset: 1,    // curinga = carta virada + 1 (K -> A). Use 0 para o mesmo valor da virada
  wildSameColor: true, // curinga só vale na MESMA COR da virada (virada 9♥ -> curingas são os 10♥ e 10♦). false = os 4 naipes
  seats: 4,
  autoPlayMs: 15000 // jogada automática se quem está na vez está desconectado
};

/* ---------- Banco de dados ---------- */
const db = new DatabaseSync(process.env.DB_FILE || path.join(__dirname, 'cacheta.db'));
db.exec(`CREATE TABLE IF NOT EXISTS rooms(code TEXT PRIMARY KEY, created INTEGER);
CREATE TABLE IF NOT EXISTS results(id INTEGER PRIMARY KEY AUTOINCREMENT, code TEXT, round INTEGER, winner TEXT, scores TEXT, ts INTEGER);`);
const insRoom = db.prepare('INSERT OR IGNORE INTO rooms(code,created) VALUES(?,?)');
const insRes = db.prepare('INSERT INTO results(code,round,winner,scores,ts) VALUES(?,?,?,?,?)');

/* ---------- Regras ---------- */
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; }
function newDeck() {
  const d = []; let id = 0;
  for (let k = 0; k < CFG.decks; k++) for (let s = 0; s < 4; s++) for (let r = 1; r <= 13; r++) d.push({ id: id++, r, s });
  return shuffle(d);
}
const seq = a => a.every((v, i) => i === 0 || v === a[i - 1] + 1);
const colorOf = c => (c.s === 1 || c.s === 2) ? 'red' : 'black'; // ♥ ♦ vermelhas, ♠ ♣ pretas
const isWild = (c, w) => CFG.wild && !!w && c.r === w.r && (w.any || colorOf(c) === w.color);
// Jogo válido: trinca (mesmo valor, naipes diferentes) ou sequência (mesmo naipe).
// Curingas substituem qualquer carta, mas cada jogo precisa de ao menos 1 carta natural.
function isMeld(c, w) {
  if (c.length < 3) return false;
  const nat = c.filter(x => !isWild(x, w));
  if (!nat.length) return false;
  if (nat.every(x => x.r === nat[0].r) && new Set(nat.map(x => x.s)).size === nat.length) return true; // trinca
  if (!nat.every(x => x.s === nat[0].s)) return false;                                                // sequência
  const run = ranks => { const r = ranks.slice().sort((a, b) => a - b);
    return new Set(r).size === r.length && r[r.length - 1] - r[0] + 1 <= c.length; };
  return run(nat.map(x => x.r)) || run(nat.map(x => x.r === 1 ? 14 : x.r)); // Ás vale 1 ou depois do K
}
function combos(a, k, s = 0, cur = [], out = []) {
  if (cur.length === k) { out.push(cur.slice()); return out; }
  for (let i = s; i < a.length; i++) { cur.push(a[i]); combos(a, k, i + 1, cur, out); cur.pop(); }
  return out;
}
function partition(cs, w) {
  if (!cs.length) return [];
  const [f, ...rest] = cs;
  for (const cb of combos(rest, CFG.meldSize - 1)) {
    const m = [f, ...cb];
    if (isMeld(m, w)) { const p = partition(rest.filter(x => !cb.includes(x)), w); if (p) return [m, ...p]; }
  }
  return null;
}
// Com handSize+1 cartas: quais descartes permitem bater?
function canBate(hand, w) {
  if (hand.length !== CFG.handSize + 1) return [];
  return hand.filter(c => partition(hand.filter(x => x !== c), w)).map(c => c.id);
}

/* ---------- Salas ---------- */
const rooms = new Map();
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function newCode() {
  let c; do { c = Array.from({ length: 5 }, () => CODE_CHARS[crypto.randomInt(CODE_CHARS.length)]).join(''); } while (rooms.has(c));
  return c;
}
function mkRoom() {
  const code = newCode();
  const room = { code, phase: 'lobby', players: Array(CFG.seats).fill(null), host: 0, deck: [], discard: [], turn: 0, tphase: 'draw',
    dir: CFG.defaultDir, round: 0, vira: null, wild: null, log: [], chat: [], result: null, history: [], timer: null };
  rooms.set(code, room); insRoom.run(code, Date.now());
  return room;
}
const mkPlayer = (name, ws) => ({ name, token: crypto.randomBytes(16).toString('hex'), ws, connected: true, ready: false, hand: [], wins: 0, points: 0 });
const log = (room, t) => { room.log.push(t); if (room.log.length > 30) room.log.shift(); };
const cleanName = n => String(n || '').replace(/[<>]/g, '').trim().slice(0, 14);

function view(room, i) {
  const me = room.players[i];
  return {
    code: room.code, phase: room.phase, host: room.host, you: i, turn: room.turn, tphase: room.tphase, dir: room.dir, round: room.round,
    deck: room.deck.length, top: room.discard.at(-1) || null, dcount: room.discard.length,
    players: room.players.map(p => p && { name: p.name, connected: p.connected, ready: p.ready, count: p.hand.length, wins: p.wins, points: p.points }),
    hand: me.hand, // cada jogador recebe somente a própria mão
    canBate: room.phase === 'playing' && room.turn === i && room.tphase === 'discard' ? canBate(me.hand, room.wild) : [],
    vira: room.vira, wild: room.wild,
    log: room.log.slice(-8), chat: room.chat.slice(-40), history: room.history.slice(-10),
    result: room.phase === 'roundEnd' ? room.result : null
  };
}
function broadcast(room) {
  room.players.forEach((p, i) => { if (p && p.ws && p.ws.readyState === 1) p.ws.send(JSON.stringify({ t: 'state', s: view(room, i) })); });
}

function startRound(room) {
  room.round++; room.phase = 'playing'; room.result = null;
  room.deck = newDeck(); room.discard = [];
  room.players.forEach(p => { if (!p) return; p.hand = room.deck.splice(0, CFG.handSize); p.ready = true; });
  room.vira = CFG.wild ? room.deck.pop() : null; // carta virada: define o curinga
  room.wild = room.vira ? { r: (room.vira.r - 1 + CFG.wildOffset) % 13 + 1, color: colorOf(room.vira), any: !CFG.wildSameColor } : null;
  room.discard.push(room.deck.pop());
  const act = room.players.map((p, i) => p ? i : -1).filter(i => i >= 0); // lugares ocupados
  room.turn = act[(room.round - 1) % act.length]; room.tphase = 'draw';
  log(room, `Rodada ${room.round} iniciada. Vez de ${room.players[room.turn].name}.`);
}
function drawCard(room, i, from) {
  const p = room.players[i];
  if (from === 'discard') {
    if (!room.discard.length) return 'Descarte vazio.';
    p.hand.push(room.discard.pop());
  } else {
    if (!room.deck.length) { // reembaralha o descarte, mantendo a carta de cima
      const top = room.discard.pop(); room.deck = shuffle(room.discard); room.discard = top ? [top] : [];
      if (!room.deck.length) return 'Monte vazio.';
    }
    p.hand.push(room.deck.pop());
  }
  room.tphase = 'discard';
  log(room, `${p.name} comprou do ${from === 'discard' ? 'descarte' : 'monte'}.`);
}
function discardCard(room, i, id) {
  const p = room.players[i], k = p.hand.findIndex(c => c.id === id);
  if (k < 0) return 'Carta inválida.';
  room.discard.push(p.hand.splice(k, 1)[0]);
  log(room, `${p.name} descartou.`);
  do { room.turn = (room.turn + room.dir + CFG.seats) % CFG.seats; } while (!room.players[room.turn]); // pula lugares vazios
  room.tphase = 'draw';
  schedule(room);
}
function bate(room, i, id) {
  const p = room.players[i];
  if (!canBate(p.hand, room.wild).includes(id)) return 'Você ainda não tem os jogos necessários.';
  const k = p.hand.findIndex(c => c.id === id);
  const out = p.hand.splice(k, 1)[0];
  const melds = partition(p.hand, room.wild);
  room.phase = 'roundEnd'; clearTimeout(room.timer);
  p.wins++; p.points += CFG.winPoints;
  room.players.forEach((q, j) => { if (q && j !== i) q.points -= CFG.lossPenalty; });
  room.result = { winner: i, melds, discarded: out, hands: room.players.map(q => q ? q.hand : null), delta: room.players.map((q, j) => !q ? null : j === i ? CFG.winPoints : -CFG.lossPenalty) };
  room.history.push({ round: room.round, winner: p.name });
  log(room, `${p.name} bateu!`);
  insRes.run(room.code, room.round, p.name, JSON.stringify(room.players.filter(Boolean).map(q => ({ name: q.name, wins: q.wins, points: q.points }))), Date.now());
}
// Jogada automática para quem está desconectado na vez
function schedule(room) {
  clearTimeout(room.timer);
  const p = room.players[room.turn];
  if (room.phase !== 'playing' || !p || p.connected) return;
  room.timer = setTimeout(() => {
    const q = room.players[room.turn];
    if (room.phase !== 'playing' || q.connected) return;
    if (room.tphase === 'draw') drawCard(room, room.turn, 'deck');
    const win = canBate(q.hand, room.wild);
    if (win.length) bate(room, room.turn, win[0]); else discardCard(room, room.turn, q.hand.at(-1).id);
    broadcast(room); schedule(room);
  }, CFG.autoPlayMs);
}

/* ---------- Mensagens do cliente ---------- */
function handle(ws, m) {
  const err = t => ws.send(JSON.stringify({ t: 'err', m: t }));
  if (m.t === 'create' || m.t === 'join') {
    const name = cleanName(m.name); if (!name) return err('Escolha um apelido.');
    let room;
    if (m.t === 'create') room = mkRoom();
    else { room = rooms.get(String(m.code || '').toUpperCase().trim()); if (!room) return err('Sala não encontrada.'); }
    if (room.phase !== 'lobby') return err('A partida desta sala já começou.');
    const seat = room.players.findIndex(p => !p); if (seat < 0) return err('Sala cheia.');
    if (room.players.some(p => p && p.name.toLowerCase() === name.toLowerCase())) return err('Apelido já usado nesta sala.');
    const p = mkPlayer(name, ws); room.players[seat] = p; if (m.t === 'create') room.host = seat;
    ws.ctx = { room, token: p.token };
    ws.send(JSON.stringify({ t: 'joined', code: room.code, token: p.token }));
    return broadcast(room);
  }
  if (m.t === 'resume') {
    const room = rooms.get(String(m.code || '').toUpperCase());
    const p = room && room.players.find(x => x && x.token === m.token);
    if (!p) return ws.send(JSON.stringify({ t: 'resume_fail' }));
    p.ws = ws; p.connected = true; ws.ctx = { room, token: p.token };
    schedule(room); return broadcast(room);
  }
  const room = ws.ctx && ws.ctx.room; if (!room) return;
  const seat = room.players.findIndex(p => p && p.token === ws.ctx.token); if (seat < 0) return;
  const me = room.players[seat], myTurn = room.phase === 'playing' && room.turn === seat;
  let e;
  switch (m.t) {
    case 'ready': if (room.phase === 'lobby') me.ready = !me.ready; break;
    case 'dir': if (seat === room.host && room.phase === 'lobby') room.dir = m.dir === 1 ? 1 : -1; break;
    case 'leave':
      if (room.phase === 'lobby') { room.players[seat] = null; ws.ctx = null; if (seat === room.host) { const n = room.players.findIndex(Boolean); if (n >= 0) room.host = n; } ws.send(JSON.stringify({ t: 'resume_fail' })); }
      break;
    case 'start': {
      if (seat !== room.host) return err('Somente o anfitrião inicia.');
      if (!['lobby', 'roundEnd'].includes(room.phase)) return;
      if (room.players.filter(Boolean).length < 2) return err('Precisa de pelo menos 2 jogadores.');
      if (room.players.some(p => p && !p.connected)) return err('Há jogador desconectado.');
      if (room.phase === 'lobby' && room.players.some((p, i) => p && i !== room.host && !p.ready)) return err('Nem todos estão prontos.');
      startRound(room); schedule(room); break;
    }
    case 'draw': if (!myTurn || room.tphase !== 'draw') return err('Não é a sua vez de comprar.'); e = drawCard(room, seat, m.from === 'discard' ? 'discard' : 'deck'); break;
    case 'discard': if (!myTurn || room.tphase !== 'discard') return err('Compre uma carta antes de descartar.'); e = discardCard(room, seat, m.id); break;
    case 'bate': if (!myTurn || room.tphase !== 'discard') return err('Você só pode bater na sua vez, depois de comprar.'); e = bate(room, seat, m.id); break;
    case 'chat': { const t = String(m.text || '').slice(0, 200).trim(); if (t) { room.chat.push({ n: me.name, t, ts: Date.now() }); if (room.chat.length > 100) room.chat.shift(); } break; }
  }
  if (e) return err(e);
  broadcast(room);
}

/* ---------- HTTP + WebSocket ---------- */
const server = http.createServer((req, res) => {
  const f = req.url.split('?')[0] === '/' ? 'index.html' : null;
  if (!f) { res.writeHead(404); return res.end('Not found'); }
  res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  fs.createReadStream(path.join(__dirname, 'public', f)).pipe(res);
});
const wss = new WebSocketServer({ server, maxPayload: 4096 });
wss.on('connection', ws => {
  ws.on('message', d => { try { handle(ws, JSON.parse(d)); } catch (_) { /* ignora mensagem malformada */ } });
  ws.on('close', () => {
    const c = ws.ctx; if (!c) return;
    const p = c.room.players.find(x => x && x.token === c.token);
    if (p && p.ws === ws) { p.connected = false; p.ws = null; broadcast(c.room); schedule(c.room); }
  });
});
// limpa salas vazias/abandonadas
setInterval(() => { for (const [k, r] of rooms) if (r.players.every(p => !p || !p.connected)) { clearTimeout(r.timer); rooms.delete(k); } }, 3600e3);
server.listen(process.env.PORT || 3000, () => console.log('CACHETA ONLINE em http://localhost:' + (process.env.PORT || 3000)));
