const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const ADMIN_KEY = process.env.ADMIN_KEY || 'change-me-now';
const TICK_MS = 50;
const DT = TICK_MS / 1000;
const W = 26;                 // map width in tiles (fixed)
const SPEED = 4.5;            // tiles / second
const RADIUS = 0.35;          // collision radius
const CATCH_DIST = 0.8;       // visible thief touched -> caught
const SEARCH_DIST = 1.6;      // seeker must be this close to search a hidden thief
const SEARCH_TIME = 1.2;      // seconds of holding E to find a hidden thief
const HIDE_CELLS = 'WBP';
const MAX_LEVEL = 100;
const GUEST_MAX_LEVEL = 3;    // levels 1-3 playable without an account
const MAX_PLAYERS = 6;
const MIN_PLAYERS = 2;
const PING_ACCURACY = 0.7;
const USERS_FILE = path.join(__dirname, 'users.json');
const PUBLIC = path.join(__dirname, 'public');
const STARTED = Date.now();

// ---------- accounts ----------
const users = fs.existsSync(USERS_FILE) ? JSON.parse(fs.readFileSync(USERS_FILE, 'utf8')) : {};
const tokens = new Map(); // token -> username
const hashPw = (pw, salt) => crypto.scryptSync(pw, salt, 32).toString('hex');
const saveUsers = () => fs.writeFileSync(USERS_FILE, JSON.stringify(users, null, 2));
const dropTokens = username => { for (const [t, u] of tokens) if (u === username) tokens.delete(t); };

// ---------- helpers ----------
const floorsFor = level => Math.min(level + 1, MAX_LEVEL + 1); // level N -> N+1 floors (ground included)
const shuffle = a => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const rnd = (a, b) => a + Math.random() * (b - a);
const clampAxis = v => Math.max(-1, Math.min(1, Number(v) || 0));
const ROOMS = [[1, 7], [9, 15], [17, 24]];

// ---------- procedural level ----------
// 7 rows per floor + roof row. Floor i (0 = ground) occupies rows top(i)..top(i)+5
// one attempt at building the floors (may be rejected by generateLevel)
function buildLevel(level) {
  const F = floorsFor(level), R = 7 * F + 1;
  const g = Array.from({ length: R }, () => Array(W).fill('#'));
  const top = i => (F - 1 - i) * 7 + 1;

  for (let i = 0; i < F; i++) {
    const t = top(i);
    for (let y = t; y < t + 6; y++) for (let x = 1; x <= 24; x++) g[y][x] = '.';
    for (let y = t; y <= t + 2; y++) { g[y][8] = '#'; g[y][16] = '#'; }
  }
  // stairs in the separator row between floor i and floor i-1
  for (let i = 1; i < F; i++) {
    const sep = top(i) + 6;
    const sx = 2 + Math.floor(Math.random() * 19);
    g[sep][sx] = 'S'; g[sep][sx + 1] = 'S'; g[sep][sx + 2] = 'S';
  }
  // lift cabins: 2-wide column at x=12-13 on every floor; the shaft walls stay closed,
  // so the lift is the only vertical link besides the stairs
  for (let i = 0; i < F; i++) for (let y = top(i); y < top(i) + 6; y++) { g[y][12] = 'L'; g[y][13] = 'L'; }
  // zig-zag partitions on every upper floor (ground floor stays open):
  //   row top+2 is a wall with its gap on the right, row top+4 is a wall with its gap on the left,
  //   so walking from the top band to the bottom corridor is a long serpentine route
  for (let i = 1; i < F; i++) {
    const t = top(i);
    for (let x = 1; x <= 24; x++) {
      if (x < 22) g[t + 2][x] = '#';
      if (x > 3) g[t + 4][x] = '#';
    }
    // the top hall is one open space, so the old room dividers come out on this floor
    g[t][8] = g[t][16] = g[t + 1][8] = g[t + 1][16] = '.';
  }
  // ground gates: exits (X) on the left wall, entries (D) on the right wall
  const gy = top(0);
  const n = Math.min(6, 2 + Math.floor((level - 1) / 10));
  const exits = shuffle([0, 1, 2, 3, 4, 5].map(k => gy + k)).slice(0, n);
  const entries = shuffle([0, 1, 2, 3, 4, 5].map(k => gy + k)).slice(0, n);
  for (const y of exits) g[y][0] = 'X';
  for (const y of entries) g[y][25] = 'D';
  // one hide spot per room
  for (let i = 0; i < F; i++) for (const [a, b] of ROOMS) {
    for (let tries = 0; tries < 30; tries++) {
      const x = a + Math.floor(Math.random() * (b - a + 1));
      const y = top(i) + Math.floor(Math.random() * 6);
      if (g[y][x] === '.') { g[y][x] = HIDE_CELLS[Math.floor(Math.random() * 3)]; break; }
    }
  }
  // treasures: level 1 = 2, level 3 = 3, level 100 = 100 (minimum 2)
  const total = Math.max(2, level);
  let placed = 0, guard = 0;
  while (placed < total && guard++ < 500000) {
    const i = 1 + Math.floor(Math.random() * (F - 1));
    const x = 1 + Math.floor(Math.random() * 24);
    const y = top(i) + Math.floor(Math.random() * 6);
    if (g[y][x] === '.') { g[y][x] = 'T'; placed++; }
  }
  return {
    rows: g.map(r => r.join('')),
    F,
    total,
    thiefSpawn: [6.5, top(F - 1) + 3.5],
    seekerSpawns: entries.map(y => [24.5, y + 0.5]),
  };
}

// every walkable tile must be reachable from a ground entry, otherwise build again
function allReachable(rows, start) {
  const R = rows.length, seen = new Set([start[1] * W + start[0]]), q = [start];
  while (q.length) {
    const [x, y] = q.pop();
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= R || rows[ny][nx] === '#') continue;
      const k = ny * W + nx;
      if (!seen.has(k)) { seen.add(k); q.push([nx, ny]); }
    }
  }
  let walkable = 0;
  for (const r of rows) for (const c of r) if (c !== '#') walkable++;
  return walkable === seen.size;
}

function generateLevel(level) {
  for (let tries = 0; tries < 200; tries++) {
    const lv = buildLevel(level);
    const start = [24, lv.seekerSpawns[0][1] | 0];
    if (allReachable(lv.rows, start)) return lv;
  }
  throw new Error('could not build a connected level ' + level);
}

const cellAt = (rows, x, y) => {
  const cx = Math.floor(x), cy = Math.floor(y);
  if (cx < 0 || cy < 0 || cx >= W || cy >= rows.length) return '#';
  return rows[cy][cx];
};
const blocked = (rows, x, y) =>
  [[-1, -1], [1, -1], [-1, 1], [1, 1]].some(([sx, sy]) => cellAt(rows, x + sx * RADIUS, y + sy * RADIUS) === '#');
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const floorIndexOf = (y, F) => F - 1 - Math.floor((y - 1) / 7);

function randomFloorCell(rows) {
  for (;;) {
    const x = Math.floor(Math.random() * W), y = Math.floor(Math.random() * rows.length);
    if (rows[y][x] === '.') return { x: x + 0.5, y: y + 0.5 };
  }
}

function moveP(rows, p) {
  let { dx, dy } = p.in;
  if (!dx && !dy) return;
  const len = Math.hypot(dx, dy);
  dx /= len; dy /= len;
  const nx = p.x + dx * SPEED * DT, ny = p.y + dy * SPEED * DT;
  if (!blocked(rows, nx, p.y)) p.x = nx;
  if (!blocked(rows, p.x, ny)) p.y = ny;
}

// ---------- rooms ----------
const rooms = new Map();
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function newCode() {
  let c;
  do { c = Array.from({ length: 4 }, () => CODE_CHARS[Math.floor(Math.random() * CODE_CHARS.length)]).join(''); } while (rooms.has(c));
  return c;
}
function newRoom(code) {
  return {
    code, players: new Map(), host: null, phase: 'lobby',
    level: 1, gameComplete: false,
    map: null, taken: new Set(),
    trail: [], lastTrailT: 0, nextPing: 0, nextFoot: 0,
    winner: null, reason: '',
    roundWins: { thief: 0, seekers: 0 },
    t: 0,
  };
}

function sendTo(list, msg) {
  const s = JSON.stringify(msg);
  for (const p of list) if (p.ws.readyState === 1) p.ws.send(s);
}

function sendMap(room, ws) {
  if (ws.readyState !== 1 || !room.map) return;
  ws.send(JSON.stringify({ type: 'map', rows: room.map.rows, total: room.map.total, F: room.map.F, level: room.level }));
}

// returns an error string, or null when the round started
function startRound(room) {
  if (room.gameComplete) { room.level = 1; room.gameComplete = false; }
  const list = [...room.players.values()];
  if (room.level > GUEST_MAX_LEVEL) {
    const guests = list.filter(p => !p.account).map(p => p.name);
    if (guests.length) return `Level ${room.level} e login lagbe. Login nai: ${guests.join(', ')}`;
  }
  room.map = generateLevel(room.level);
  room.taken = new Set();
  const thief = list[Math.floor(Math.random() * list.length)];
  let s = 0;
  for (const p of list) {
    p.role = p.id === thief.id ? 'thief' : 'seeker';
    p.hidden = false; p.caught = false; p.loot = 0; p.searchT = 0;
    p.in = { dx: 0, dy: 0, act: false };
    p.actPrev = false; p.actPrevLift = false; p.dnPrev = false; p.liftCd = 0;
    if (p.role === 'thief') [p.x, p.y] = room.map.thiefSpawn;
    else [p.x, p.y] = room.map.seekerSpawns[s++ % room.map.seekerSpawns.length];
  }
  Object.assign(room, {
    phase: 'playing', winner: null, reason: '',
    trail: [], lastTrailT: room.t,
    nextPing: room.t + rnd(20, 40), nextFoot: room.t + rnd(25, 45),
  });
  for (const p of list) sendMap(room, p.ws);
  return null;
}

function endRound(room, winner, reason) {
  room.phase = 'ended';
  room.winner = winner;
  room.reason = reason;
  room.roundWins[winner]++;
  if (winner === 'thief') {
    if (room.level >= MAX_LEVEL) { room.gameComplete = true; room.reason = 'Sob 100 level shesh! Game complete'; }
    else { room.level += 1; room.reason = `${reason} Next level: ${room.level}`; }
  }
}

function catchThief(room, thief) {
  thief.caught = true;
  endRound(room, 'seekers', 'Thief dhora porche!');
}

function tick(room) {
  room.t += DT;
  if (room.phase !== 'playing') return;
  const rows = room.map.rows;
  const list = [...room.players.values()];
  const thief = list.find(p => p.role === 'thief');
  const seekers = list.filter(p => p.role === 'seeker');

  // lift: E = go up one floor, Q = go down one floor (only while standing on a lift cabin)
  for (const p of list) {
    if (p.caught) continue;
    p.liftCd = Math.max(0, (p.liftCd || 0) - DT);
    const up = p.in.act && !p.actPrevLift;
    const down = p.in.dn && !p.dnPrev;
    p.actPrevLift = p.in.act;
    p.dnPrev = p.in.dn;
    if ((up || down) && p.liftCd <= 0 && cellAt(rows, p.x, p.y) === 'L') {
      const ny = p.y + (up ? -7 : 7);
      if (ny > 0 && ny < rows.length && cellAt(rows, p.x, ny) === 'L') {
        p.y = ny;
        p.liftCd = 0.6;
      }
    }
  }

  // movement (moving breaks a hide)
  for (const p of list) {
    if (p.caught) continue;
    if (p.role === 'thief' && (p.in.dx || p.in.dy)) p.hidden = false;
    if (!p.hidden) moveP(rows, p);
  }

  if (thief && !thief.caught) {
    // treasures are picked up by walking over them
    const cx = Math.floor(thief.x), cy = Math.floor(thief.y);
    const key = `${cx},${cy}`;
    if (rows[cy][cx] === 'T' && !room.taken.has(key)) {
      room.taken.add(key);
      thief.loot += 1;
    }
    // hide toggle on E press
    const pressed = thief.in.act && !thief.actPrev;
    if (pressed && HIDE_CELLS.includes(cellAt(rows, thief.x, thief.y))) thief.hidden = !thief.hidden;
    thief.actPrev = thief.in.act;
  }

  // seekers: hold E near a hidden thief to search; touching a visible thief catches
  for (const s of seekers) {
    if (s.caught || !thief || thief.caught) { s.searchT = 0; continue; }
    if (thief.hidden) {
      if (s.in.act && dist(s, thief) <= SEARCH_DIST) {
        s.searchT += DT;
        if (s.searchT >= SEARCH_TIME) return catchThief(room, thief);
      } else {
        s.searchT = 0;
      }
    } else if (dist(s, thief) <= CATCH_DIST) {
      return catchThief(room, thief);
    }
  }

  // escape: all treasures collected and standing on an exit gate
  if (thief && !thief.caught && thief.loot >= room.map.total && cellAt(rows, thief.x, thief.y) === 'X') {
    return endRound(room, 'thief', 'Sob loot niye palala!');
  }

  // trail (footprint hints)
  if (thief && !thief.hidden && room.t - room.lastTrailT >= 0.5) {
    room.lastTrailT = room.t;
    room.trail.push({ x: thief.x, y: thief.y, t: room.t });
    room.trail = room.trail.filter(s => room.t - s.t <= 15);
  }

  // sound hint: names the floor the thief is on (right 70% of the time)
  if (thief && room.t >= room.nextPing) {
    const F = room.map.F;
    const tf = floorIndexOf(thief.y, F);
    let f = tf;
    if (Math.random() >= PING_ACCURACY) {
      f = Math.floor(Math.random() * F);
      if (f === tf) f = (f + 1) % F;
    }
    const name = f === 0 ? 'Ground floor' : `Floor ${f}`;
    sendTo(seekers, { type: 'hint', kind: 'sound', text: `${name}-e shabda` });
    room.nextPing = room.t + rnd(20, 40);
  }

  // footprint hint: 70% from the thief's real trail, 30% decoy
  if (thief && room.t >= room.nextFoot) {
    let pos;
    if (room.trail.length && Math.random() < 0.7) {
      const s = room.trail[Math.floor(Math.random() * room.trail.length)];
      pos = { x: s.x, y: s.y };
    } else {
      pos = randomFloorCell(rows);
    }
    sendTo(seekers, { type: 'footprint', x: pos.x, y: pos.y, ttl: 8 });
    room.nextFoot = room.t + rnd(25, 45);
  }
}

function broadcast(room) {
  const takenKeys = [...room.taken];
  for (const viewer of room.players.values()) {
    if (viewer.ws.readyState !== 1) continue;
    const players = [];
    for (const p of room.players.values()) {
      const self = p.id === viewer.id;
      // hidden thief is invisible to seekers
      if (p.role === 'thief' && p.hidden && viewer.role !== 'thief' && !self) continue;
      let role = 'unknown';
      if (self) role = p.role;
      else if (viewer.role === 'thief' && p.role === 'seeker') role = 'seeker';
      players.push({
        id: p.id, name: p.name, account: !!p.account,
        x: p.x ?? null, y: p.y ?? null,
        self, role,
        hidden: self ? p.hidden : false,
        caught: p.caught,
        loot: self ? (p.loot || 0) : 0,
      });
    }
    viewer.ws.send(JSON.stringify({
      type: 'state',
      phase: room.phase,
      level: room.level,
      total: room.map ? room.map.total : 0,
      gameComplete: room.gameComplete,
      takenKeys,
      isHost: room.host === viewer.id,
      winner: room.winner,
      reason: room.reason,
      roundWins: room.roundWins,
      myRole: viewer.role,
      searchT: viewer.searchT || 0,
      players,
    }));
  }
}

// ---------- HTTP: static pages, account API, admin API ----------
function sendJson(res, code, obj) {
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify(obj));
}
function sendFile(res, file, type) {
  fs.readFile(path.join(PUBLIC, file), (err, data) => {
    if (err) { res.writeHead(404); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': type });
    res.end(data);
  });
}
function readBody(req, cb) {
  let body = '';
  req.on('data', c => { body += c; if (body.length > 20000) req.destroy(); });
  req.on('end', () => {
    let d = {};
    try { d = body ? JSON.parse(body) : {}; } catch { d = null; }
    cb(d);
  });
}
const isAdmin = req => req.headers['x-admin-key'] === ADMIN_KEY;

function handleAccount(req, res, d) {
  const username = String(d.username || '').trim();
  const password = String(d.password || '');
  if (!/^[A-Za-z0-9_]{3,12}$/.test(username)) return sendJson(res, 400, { error: 'Username 3-12 letter/number hote hobe' });
  if (password.length < 6) return sendJson(res, 400, { error: 'Password kom-pokkhe 6 character' });
  if (req.url === '/api/signup') {
    if (users[username]) return sendJson(res, 409, { error: 'Ei username ache' });
    const salt = crypto.randomBytes(16).toString('hex');
    users[username] = { salt, hash: hashPw(password, salt), banned: false };
    saveUsers();
  } else {
    const u = users[username];
    if (!u || hashPw(password, u.salt) !== u.hash) return sendJson(res, 401, { error: 'Username ba password bhul' });
    if (u.banned) return sendJson(res, 403, { error: 'Ei account bondho kora hoyeche' });
  }
  const token = crypto.randomBytes(24).toString('hex');
  tokens.set(token, username);
  sendJson(res, 200, { token, username });
}

function handleAdmin(req, res, pathname) {
  if (!isAdmin(req)) return sendJson(res, 401, { error: 'Admin key bhul' });

  if (req.method === 'GET' && pathname === '/api/admin/stats') {
    return sendJson(res, 200, {
      uptimeSec: Math.floor((Date.now() - STARTED) / 1000),
      users: Object.keys(users).length,
      banned: Object.values(users).filter(u => u.banned).length,
      sessions: tokens.size,
      rooms: [...rooms.values()].map(r => ({
        code: r.code, phase: r.phase, level: r.level, total: r.map ? r.map.total : 0,
        players: [...r.players.values()].map(p => ({ name: p.name, account: p.account, role: p.role })),
      })),
    });
  }
  if (req.method === 'GET' && pathname === '/api/admin/users') {
    return sendJson(res, 200, Object.entries(users).map(([username, u]) => ({ username, banned: !!u.banned })));
  }

  if (req.method !== 'POST') return sendJson(res, 405, { error: 'Method not allowed' });
  readBody(req, d => {
    if (d === null) return sendJson(res, 400, { error: 'Bad JSON' });
    const username = String(d.username || '');
    if (pathname === '/api/admin/delete-user') {
      if (!users[username]) return sendJson(res, 404, { error: 'User nai' });
      delete users[username]; dropTokens(username); saveUsers();
      return sendJson(res, 200, { ok: true });
    }
    if (pathname === '/api/admin/ban') {
      if (!users[username]) return sendJson(res, 404, { error: 'User nai' });
      users[username].banned = !!d.banned;
      if (users[username].banned) dropTokens(username);
      saveUsers();
      return sendJson(res, 200, { ok: true });
    }
    if (pathname === '/api/admin/reset-password') {
      const password = String(d.password || '');
      if (!users[username]) return sendJson(res, 404, { error: 'User nai' });
      if (password.length < 6) return sendJson(res, 400, { error: 'Password kom-pokkhe 6 character' });
      const salt = crypto.randomBytes(16).toString('hex');
      users[username].salt = salt; users[username].hash = hashPw(password, salt);
      dropTokens(username); saveUsers();
      return sendJson(res, 200, { ok: true });
    }
    if (pathname === '/api/admin/close-room') {
      const r = rooms.get(String(d.code || '').toUpperCase());
      if (!r) return sendJson(res, 404, { error: 'Room nai' });
      for (const p of r.players.values()) {
        if (p.ws.readyState === 1) p.ws.send(JSON.stringify({ type: 'error', text: 'Admin room bondho korlo' }));
        p.ws.close();
      }
      rooms.delete(r.code);
      return sendJson(res, 200, { ok: true });
    }
    if (pathname === '/api/admin/set-level') {
      const r = rooms.get(String(d.code || '').toUpperCase());
      if (!r) return sendJson(res, 404, { error: 'Room nai' });
      if (r.phase === 'playing') return sendJson(res, 409, { error: 'Round chole, ektu pore try koro' });
      r.level = Math.max(1, Math.min(MAX_LEVEL, parseInt(d.level, 10) || 1));
      r.gameComplete = false;
      return sendJson(res, 200, { ok: true, level: r.level });
    }
    return sendJson(res, 404, { error: 'Unknown admin action' });
  });
}

const server = http.createServer((req, res) => {
  const pathname = (req.url || '/').split('?')[0];

  if (req.method === 'POST' && (pathname === '/api/signup' || pathname === '/api/login')) {
    return readBody(req, d => (d === null ? sendJson(res, 400, { error: 'Bad request' }) : handleAccount(req, res, d)));
  }
  if (pathname.startsWith('/api/admin/')) return handleAdmin(req, res, pathname);
  if (pathname === '/admin') return sendFile(res, 'admin.html', 'text/html; charset=utf-8');
  return sendFile(res, 'index.html', 'text/html; charset=utf-8');
});

// ---------- WebSocket ----------
const wss = new WebSocketServer({ server });

wss.on('connection', ws => {
  const id = Math.random().toString(36).slice(2, 10);
  let room = null;
  const reply = msg => { if (ws.readyState === 1) ws.send(JSON.stringify(msg)); };
  const fail = text => reply({ type: 'error', text });

  ws.on('message', raw => {
    let m;
    try { m = JSON.parse(raw); } catch { return; }

    if (m.type === 'create' || m.type === 'join') {
      if (room) return fail('Tumi already room-e aso');
      const account = (m.token && tokens.get(m.token)) || null;
      let name = String(m.name || '').trim().slice(0, 12);
      if (!name) name = account || 'Guest';
      let r;
      if (m.type === 'create') {
        r = newRoom(newCode());
        rooms.set(r.code, r);
      } else {
        r = rooms.get(String(m.code || '').toUpperCase());
        if (!r) return fail('Room code pawa jay nai');
        if (r.phase === 'playing') return fail('Round chole, ektu pore ashun');
        if (r.players.size >= MAX_PLAYERS) return fail('Room bhora');
      }
      if (!r.host) r.host = id;
      r.players.set(id, {
        id, ws, name, account, role: null,
        x: null, y: null, hidden: false, caught: false, loot: 0,
        searchT: 0, in: { dx: 0, dy: 0, act: false }, actPrev: false,
      });
      room = r;
      reply({ type: 'joined', id, code: r.code, account });
      if (r.map) sendMap(r, ws);
      return;
    }

    if (!room) return;
    const p = room.players.get(id);
    if (!p) return;

    if (m.type === 'input') {
      p.in = { dx: clampAxis(m.dx), dy: clampAxis(m.dy), act: !!m.act, dn: !!m.dn };
    } else if (m.type === 'start') {
      if (room.host !== id) return fail('Host-i round shuru korte parbe');
      if (room.players.size < MIN_PLAYERS) return fail(`Kom-pokkhe ${MIN_PLAYERS} jon lagbe`);
      if (room.phase === 'playing') return;
      const err = startRound(room);
      if (err) fail(err);
    }
  });

  ws.on('close', () => {
    if (!room) return;
    room.players.delete(id);
    if (room.players.size === 0) { rooms.delete(room.code); return; }
    if (room.host === id) room.host = room.players.keys().next().value;
    if (room.phase === 'playing' && ![...room.players.values()].some(p => p.role === 'thief')) {
      endRound(room, 'seekers', 'Thief disconnect hoye gese');
    }
  });
});

setInterval(() => {
  for (const r of rooms.values()) { tick(r); broadcast(r); }
}, TICK_MS);

server.listen(PORT, () => console.log(`The Grand Hide running on port ${PORT}`));
