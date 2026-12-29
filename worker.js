// Modul Live BSD — proiect paralel, fotbal live pe date BSD (Bzzoiro).
// Exercitiu pe hartie, fara promisiune de profit. Tinta: probabilitati calibrate
// (spune 75% -> iese ~75% pe sute de alarme), nu profit garantat.
// Ruleaza in paralel cu Modulul Live Multisport (SportScore), neatins.
// Secrete DOAR in Cloudflare: BSD_API_KEY, TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID,
// MOVIODDS_API_KEY (optional: arbitru de prospetime; fara el, degradare gratioasa).
// Cote: baza lambda din cotele pre-meci BSD; cota notificabila e cota live BSD
// (randuri is_live, snapshot 15 min, consensus gratuit). Fara cota live = nicio
// notificare. Nu inventam cote.

const MIN_ODDS = 1.30;
const MIN_PROB = 0.70;
const MIN_PROB_CORNERS = 0.73;
const MODEL_WEIGHT = 0.45;
const ANTI_TRAP_PP = 0.18;
// Poarta dezacord stransa 25pp -> 12pp dupa prima masuratoare reala
// (29.12.2026): Tropezon-Rayo Cantabria Peste 1,5 @1,335 BSD (model 87,7% vs
// implicit ~74,9% = dezacord ~13pp) avea pe Superbet 1,08 — cota BSD era veche,
// probabil dinainte de un gol, desi updated_at parea proaspat (4 min).
// Dezacordul mare model peste cota afisata = tiparul de cota ramasa in urma.
const MAX_DISAGREE_PP = 0.12;
const MAX_ODDS_AGE_MIN = 16; // peste ciclul snapshot de 15 min = cota nerecitita
const MAX_MODEL_PROB = 0.97;
const MOMENTUM_MAX_EFFECT = 0.07; // momentum temperat: max +-7% pe lambda (NU +-15% orb)
const MOMENTUM_STRONG = 0.35;     // prag |momentum| pentru raportarea separata
const MAX_STATS_PER_RUN = 10;
const MAX_NEW_BASES_PER_RUN = 3;
const MAX_REQ_PER_RUN = 24;       // cereri BSD per rulare
const BSD_DAY_BRAKE = 6000;       // frana: scanare la 3 min + anunt o data/zi
const MAX_NOTIF_PER_MATCH = 2;
const MAX_NOTIF_PER_RUN = 8;
const LOG_MAX = 300;
// Arbitru MoviOdds (aprobat 29.12.2026, dupa oprirea Dropping Odds de catre
// utilizator; bugetul gratuit 5.000 cereri/luna e liber): o verificare per
// alarma candidata, inainte de Telegram. Respinge cota BSD veche cand e mult
// peste cota bet365 proaspata: raport >1,10 SAU diferenta implicita >8pp.
// Masuratoarea Tropezon: 1,335 vs 1,08 = raport 1,24, diferenta ~17,7pp.
const MOVI_MONTH_BRAKE = 4800;
const MOVI_MAX_RATIO = 1.10;
const MOVI_MAX_IMPLIED_PP = 0.08;
const BLOCK_SIZE = 10;
const BLOCK_WAIT_MS = 6 * 3600 * 1000;
const TZ = "Europe/Bucharest";

const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const num = (x) => { const n = parseFloat(x); return Number.isFinite(n) ? n : null; };
function roParts(now) {
  const parts = new Intl.DateTimeFormat("en-CA", { timeZone: TZ, year: "numeric", month: "2-digit",
    day: "2-digit", hour: "2-digit", minute: "2-digit", hour12: false }).formatToParts(now);
  const g = (t) => parts.find((p) => p.type === t).value;
  return { day: g("year") + "-" + g("month") + "-" + g("day"), hour: +g("hour") % 24, minute: +g("minute") };
}
function inWindow(now) { const { hour, minute } = roParts(now); const t = hour * 60 + minute; return t >= 540 && t <= 1410; }
function fmtTimeRO(ms) { const { hour, minute } = roParts(new Date(ms)); return String(hour).padStart(2, "0") + ":" + String(minute).padStart(2, "0"); }
function poissonPmf(k, lam) { let f = 1; for (let i = 2; i <= k; i++) f *= i; return Math.exp(-lam) * Math.pow(lam, k) / f; }

// ---------- matematica fotbal (din codul utilizatorului, adaptata) ----------
function scoreMatrix(lh, la) {
  const MAXG = 10, h = [], a = [];
  for (let i = 0; i <= MAXG; i++) { h.push(poissonPmf(i, lh)); a.push(poissonPmf(i, la)); }
  const total = h.reduce((s, x) => s + x, 0) * a.reduce((s, x) => s + x, 0);
  return h.map((x) => a.map((y) => x * y / total));
}
function marketsFromLambdas(lh, la, hs, as) {
  const out = { home: 0, draw: 0, away: 0, btts: 0, over: {} };
  const m = scoreMatrix(lh, la);
  for (let i = 0; i < m.length; i++) for (let j = 0; j < m[i].length; j++) {
    const p = m[i][j], h = hs + i, a = as + j;
    out[h > a ? "home" : a > h ? "away" : "draw"] += p;
    if (h && a) out.btts += p;
    for (const line of [0.5, 1.5, 2.5, 3.5, 4.5, 5.5]) if (h + a > line) out.over[line] = (out.over[line] || 0) + p;
  }
  return out;
}
function devig(oddsArr) {
  const inv = oddsArr.map((o) => 1 / o), s = inv.reduce((x, y) => x + y, 0);
  return inv.map((x) => x / s);
}
// Goluri asteptate pre-meci deduse din cote (fit Poisson pe 1X2 + peste/sub 2,5)
function priorLambdas(odds) {
  if (!odds || !odds.home_win || !odds.draw || !odds.away_win) return { lh: 1.45, la: 1.15, fromOdds: false };
  const [ph, pd, pa] = devig([odds.home_win, odds.draw, odds.away_win]);
  let po = null;
  if (odds.over_25_goals && odds.under_25_goals) po = devig([odds.over_25_goals, odds.under_25_goals])[0];
  let best = [1.45, 1.15], bestErr = Infinity;
  for (let lh = 0.2; lh <= 3.5; lh += 0.05) for (let la = 0.2; la <= 3.5; la += 0.05) {
    const m = marketsFromLambdas(lh, la, 0, 0);
    let err = (m.home - ph) ** 2 + (m.draw - pd) ** 2 + (m.away - pa) ** 2;
    if (po !== null) err += ((m.over[2.5] || 0) - po) ** 2;
    if (err < bestErr) { bestErr = err; best = [lh, la]; }
  }
  return { lh: best[0], la: best[1], fromOdds: true };
}
function timePlayed(minute) { // fractia din goluri consumata (repriza 2 mai bogata)
  if (minute <= 45) return 0.45 * Math.max(minute, 0) / 45;
  return Math.min(0.45 + 0.55 * (minute - 45) / 45, 0.96);
}
function proxyXg(shots, onTarget) { return 0.25 * onTarget + 0.04 * Math.max(shots - onTarget, 0); }
// Lambda ramasa: prior + xG live (shrinkage Gamma-Poisson) + rosu + scor.
// Coeficientii sunt euristici de calibrat pe jurnal, nu adevaruri.
function liveLambdas(base, st) {
  const done = timePlayed(st.minute);
  const one = (prior, xg, shots, onTarget, reds, oppReds, goals, oppGoals) => {
    let seen, k;
    if (xg !== null && xg !== undefined) { seen = xg; k = 1.2; }
    else if (shots) { seen = proxyXg(shots, onTarget); k = 2.0; }
    else { seen = prior * done; k = 1.2; }
    const form = (k + seen) / (k + prior * done);
    let lam = prior * (1 - done) * form;
    lam *= Math.pow(0.67, Math.min(reds, 3)) * Math.pow(1.20, Math.min(oppReds, 3));
    if (st.minute >= 30 && goals !== oppGoals) lam *= goals < oppGoals ? 1.10 : 0.93;
    return Math.max(lam, 0.01);
  };
  return [
    one(base.lh, st.xgH, st.shotsH, st.onH, st.redH, st.redA, st.h, st.a),
    one(base.la, st.xgA, st.shotsA, st.onA, st.redA, st.redH, st.a, st.h),
  ];
}
// Momentum BSD ultimele 10 minute, normalizat -1..1; efect plafonat +-7%.
function momentumValue(points, minute) {
  if (!Array.isArray(points) || !points.length) return 0;
  const peak = Math.max(...points.map((p) => Math.abs(num(p.v) || 0)), 0);
  const recent = points.filter((p) => minute - 10 <= p.m && p.m <= minute).map((p) => num(p.v) || 0);
  if (!recent.length || !peak) return 0;
  return clamp(recent.reduce((s, x) => s + x, 0) / recent.length / peak, -1, 1);
}
function applyMomentum(lh, la, mom) {
  const e = clamp(mom, -1, 1) * MOMENTUM_MAX_EFFECT;
  return [lh * (1 + e), la * (1 - e)];
}
// Auto-calibrare: factor global din propriile alarme decontate.
function calibrationFactor(cal) {
  if (!cal) return 1;
  return clamp((cal.actual + 20) / (cal.expected + 20), 0.7, 1.3);
}
function minuteBand(minute) {
  const bands = [[0, 15], [15, 30], [30, 45], [45, 60], [60, 75], [75, 91]];
  for (const [a, b] of bands) if (minute >= a && minute < b) return a + "-" + Math.min(b, 90);
  return "75-90";
}

// ---------- BSD API ----------
let reqCount = 0;
async function bsdFetch(env, path, params) {
  reqCount++;
  const qs = params ? "?" + new URLSearchParams(params).toString() : "";
  const r = await fetch("https://sports.bzzoiro.com/api/v2/" + path + qs, {
    headers: { Authorization: "Token " + String(env.BSD_API_KEY || "").trim(), "User-Agent": "modul-live-bsd/1.0" },
  });
  if (!r.ok) throw new Error("BSD HTTP " + r.status + " " + path);
  return r.json();
}
function teamName(ev, side) {
  const t = ev[side + "_team"];
  return (t && typeof t === "object" ? t.name : t) || side;
}
function teamId(ev, side) {
  const t = ev[side + "_team"];
  return ev[side + "_team_id"] || (t && typeof t === "object" ? t.id : null);
}
function normEvent(ev) {
  return {
    id: ev.id || ev.event_id, home: teamName(ev, "home"), away: teamName(ev, "away"),
    competition: (ev.league && (ev.league.name || ev.league)) || ev.competition || "",
    status: ev.status || "", minute: num(ev.current_minute) || 0,
    h: num(ev.home_score) || 0, a: num(ev.away_score) || 0,
    kickoff: ev.event_date || ev.kickoff_utc || ev.start_time || ev.date || null, raw: ev,
  };
}
function parseStats(data, m) {
  const s = (data && data.stats) || {};
  const side = (x) => {
    const v = s[x] || {};
    let xg = v.xg; if (xg && typeof xg === "object") xg = xg.actual;
    return { xg: num(xg), shots: num(v.total_shots) || 0, on: num(v.shots_on_target) || 0,
      corners: num(v.corner_kicks) || 0, poss: num(v.ball_possession) || 50,
      red: num(v.red_cards) || 0, yellow: num(v.yellow_cards) || 0 };
  };
  const H = side("home"), A = side("away");
  return { minute: m.minute, h: m.h, a: m.a,
    xgH: H.xg, xgA: A.xg, shotsH: H.shots, shotsA: A.shots, onH: H.on, onA: A.on,
    cornersH: H.corners, cornersA: A.corners, redH: H.red, redA: A.red,
    momentum: momentumValue(data && data.momentum, m.minute) };
}
async function buildBase(env, m) {
  // baza pre-meci o data per meci: cote (fit lambda) + forma 20% + H2H mic
  let odds = {};
  try { odds = (await bsdFetch(env, "events/" + m.id + "/odds/")).odds || {}; } catch (e) { /* fara cote: medii generice */ }
  const prior = priorLambdas(odds);
  let lh = prior.lh, la = prior.la;
  const sources = prior.fromOdds ? ["cote"] : [];
  let info = {};
  try { info = await bsdFetch(env, "events/" + m.id + "/"); } catch (e) { /* optional */ }
  const formOf = async (tid) => {
    if (!tid) return null;
    try {
      const today = new Date(), from = new Date(today - 150 * 86400000);
      const d = await bsdFetch(env, "events/", { team_id: tid, status: "finished", limit: 50,
        date_from: from.toISOString().slice(0, 10), date_to: today.toISOString().slice(0, 10) });
      const rows = (d.results || d.events || []).slice()
        .sort((x, y) => String(y.event_date || "").localeCompare(String(x.event_date || "")));
      const goals = [];
      for (const e of rows) {
        const hs = num(e.home_score), as = num(e.away_score);
        if (hs === null || as === null) continue;
        if (teamId(e, "home") === tid) goals.push([hs, as]);
        else if (teamId(e, "away") === tid) goals.push([as, hs]);
        if (goals.length >= 10) break;
      }
      if (goals.length < 4) return null;
      return [goals.reduce((s, g) => s + g[0], 0) / goals.length,
              goals.reduce((s, g) => s + g[1], 0) / goals.length];
    } catch (e) { return null; }
  };
  const fh = await formOf(teamId(info, "home"));
  const fa = await formOf(teamId(info, "away"));
  if (fh && fa) {
    const model = [(fh[0] + fa[1]) / 2 * 1.1, (fa[0] + fh[1]) / 2 * 0.9];
    const w = prior.fromOdds ? 0.2 : 0.7;
    lh = (1 - w) * lh + w * model[0]; la = (1 - w) * la + w * model[1];
    sources.push("forma");
  }
  try {
    const h2h = await bsdFetch(env, "events/" + m.id + "/h2h/");
    if ((h2h.total_matches || 0) >= 4 && h2h.avg_total_goals) {
      const scale = 0.95 + 0.05 * h2h.avg_total_goals / (lh + la);
      lh *= scale; la *= scale; sources.push("h2h");
    }
  } catch (e) { /* optional */ }
  return { lh, la, sources, odds };
}

// ---------- cote live BSD ----------
// Documentatia BSD (verificata 29.12.2026): pre-match si in-play sunt randuri
// separate, deosebite prin is_live. Feedul e snapshot la 15 minute (cache ~3
// min), cheia gratuita primeste pretul consensus. updated_at = ultima
// observare, nu ultima miscare. Inregistram varsta cotei si o afisam.
function parseBsdOdds(rows) {
  const out = [];
  for (const r of rows || []) {
    const odds = num(r.decimal_odds);
    if (!odds || odds <= 1) continue;
    const market = String(r.market || "");
    const outcome = String(r.outcome || "");
    const line = num(r.line);
    let type = null, side = null, ln = null;
    if (market === "1x2") { type = "1x2"; side = outcome === "HOME" ? "home" : outcome === "AWAY" ? "away" : outcome === "DRAW" ? "draw" : null; }
    else if (/^over_under_/.test(market)) { type = "ou"; side = outcome; ln = line !== null ? line : num(market.slice(-2)) / 10; }
    else if (market === "btts") { type = "gg"; side = outcome; }
    else if (market === "draw_no_bet") { type = "ah"; side = outcome === "HOME" ? "home" : "away"; ln = 0; }
    else if (market === "total_corners") { type = "corners"; side = outcome; ln = line; }
    // asian_handicap fotbal: exclus (utilizatorul a scos handicapul; DNB ramane)
    if (!type || !side) continue;
    // Campuri de miscare (documentatia BSD): previous_decimal_odds null =
    // linia nu s-a miscat niciodata; movement SHORTENING/DRIFTING sau gol;
    // opening_decimal_odds = prima cota inregistrata. Un rand in-play poate
    // purta ultimul pret pre-meci daca linia nu a fost re-pretuita de la start.
    // Defensiv: campurile lipsa (undefined) = necunoscut, nu dovada.
    const prev = "previous_decimal_odds" in r ? num(r.previous_decimal_odds) : undefined;
    const opening = "opening_decimal_odds" in r ? num(r.opening_decimal_odds) : undefined;
    const movement = "movement" in r ? (r.movement || null) : undefined;
    const neverMoved = prev === null && !movement &&
      (opening === null || opening === undefined || Math.abs(odds - opening) < 0.005);
    out.push({ type, side, line: ln, odds, company: r.bookmaker_name || r.bookmaker_slug || "consensus",
      updatedAt: r.updated_at || null, isLive: r.is_live === true,
      previousOdds: prev === undefined ? null : prev,
      openingOdds: opening === undefined ? null : opening,
      movement: movement === undefined ? null : movement, neverMoved });
  }
  return out;
}
function oddsAgeMin(updatedAt, nowMs) {
  if (!updatedAt) return null;
  const t = Date.parse(updatedAt);
  return Number.isFinite(t) ? Math.max(0, Math.round((nowMs - t) / 60000)) : null;
}

// ---------- candidati ----------
function footballCandidates(m, base, st, calibFactor) {
  let [lh, la] = liveLambdas(base, st);
  [lh, la] = applyMomentum(lh, la, st.momentum);
  const mk = marketsFromLambdas(lh, la, st.h, st.a);
  const cap = (p) => clamp(p * calibFactor, 0.01, MAX_MODEL_PROB);
  const cands = [];
  const reasonBase = "goluri asteptate " + base.lh.toFixed(2) + "-" + base.la.toFixed(2) +
    " (" + (base.sources.join("+") || "medii") + "); live min " + st.minute + ", scor " + st.h + "-" + st.a +
    (st.xgH !== null ? ", xG " + st.xgH.toFixed(2) + "-" + st.xgA.toFixed(2) : ", fara xG") +
    ", ramase " + lh.toFixed(2) + "-" + la.toFixed(2) +
    (Math.abs(st.momentum) >= 0.1 ? ", momentum " + (st.momentum > 0 ? "+" : "") + st.momentum.toFixed(2) : "");
  const add = (type, side, line, p, label) => cands.push({ type, side, line, modelProb: cap(p), label, reason: reasonBase,
    settle: { kind: type, side, line } });
  add("1x2", "home", null, mk.home, "Victorie " + m.home);
  add("1x2", "draw", null, mk.draw, "Egal");
  add("1x2", "away", null, mk.away, "Victorie " + m.away);
  const dnbH = mk.home / Math.max(mk.home + mk.away, 0.001);
  add("ah", "home", 0, dnbH, "DNB (fara egal) " + m.home);
  add("ah", "away", 0, 1 - dnbH, "DNB (fara egal) " + m.away);
  for (const line of [0.5, 1.5, 2.5, 3.5, 4.5]) {
    const over = mk.over[line] || 0;
    add("ou", "over", line, over, "Peste " + String(line).replace(".", ",") + " goluri");
    add("ou", "under", line, 1 - over, "Sub " + String(line).replace(".", ",") + " goluri");
  }
  add("gg", "yes", null, mk.btts, "GG (ambele marcheaza)");
  add("gg", "no", null, 1 - mk.btts, "GG Nu");
  if (st.minute < 45 && st.h + st.a === 0) {
    const share = (timePlayed(45) - timePlayed(st.minute)) / Math.max(1 - timePlayed(st.minute), 0.01);
    add("htgoal", "yes", null, 1 - Math.exp(-(lh + la) * share), "Gol in prima repriza");
  }
  // cornere: ritm din meci regresat spre media 10/meci
  const cornersNow = st.cornersH + st.cornersA;
  const rate = (10 * 3 + cornersNow) / (90 * 3 + Math.max(st.minute, 1));
  const expectedFinal = cornersNow + rate * Math.max(90 - st.minute, 0);
  for (const line of [7.5, 8.5, 9.5, 10.5, 11.5]) {
    let pOver = 0;
    for (let k = Math.floor(line) + 1 - cornersNow; k <= 25; k++) if (k >= 0) pOver += poissonPmf(k, Math.max(expectedFinal - cornersNow, 0.01));
    add("corners", "over", line, clamp(pOver, 0.01, 0.99), "Cornere Peste " + String(line).replace(".", ","));
    add("corners", "under", line, clamp(1 - pOver, 0.01, 0.99), "Cornere Sub " + String(line).replace(".", ","));
  }
  return cands;
}
function alreadyDecided(st, c) {
  const total = st.h + st.a;
  if (c.type === "ou") return total > c.line; // peste deja iesit / sub deja pierdut
  if (c.type === "gg") return st.h > 0 && st.a > 0;
  if (c.type === "htgoal") return total > 0 || st.minute >= 45;
  if (c.type === "corners") return (st.cornersH + st.cornersA) > c.line;
  return false;
}
function attachOdds(cands, markets, st, nowMs) {
  const out = [];
  for (const c of cands) {
    if (alreadyDecided(st, c)) continue;
    const rows = markets.filter((r) => r.type === c.type && r.side === c.side &&
      (c.line === null || r.line === c.line));
    if (!rows.length) continue;
    const best = rows.reduce((a, b) => (b.odds > a.odds ? b : a));
    // implied de-vig pe perechea aceleiasi piete/linii, daca exista
    const pairSide = { home: "away", away: "home", over: "under", under: "over", yes: "no", no: "yes" }[c.side];
    const pair = pairSide ? markets.filter((r) => r.type === c.type && r.side === pairSide &&
      (c.line === null || r.line === c.line)).sort((a, b) => b.odds - a.odds)[0] : null;
    const implied = pair ? devig([best.odds, pair.odds])[0] : 1 / best.odds;
    const blended = MODEL_WEIGHT * c.modelProb + (1 - MODEL_WEIGHT) * implied;
    out.push({ ...c, odds: best.odds, company: best.company, implied, blended,
      minute: st.minute, disagreePp: Math.round((c.modelProb - implied) * 1000) / 10,
      neverMoved: best.neverMoved === true, oddsMovement: best.movement || null,
      oddsAgeMin: oddsAgeMin(best.updatedAt, nowMs) });
  }
  return out;
}
function minProbFor(c) { return c.type === "corners" ? MIN_PROB_CORNERS : MIN_PROB; }
function passesGates(c) {
  if (c.odds < MIN_ODDS) return false;
  if (c.blended < minProbFor(c)) return false;
  if (c.modelProb < minProbFor(c) - 0.08) return false;
  if (c.implied < c.blended - ANTI_TRAP_PP) return false;
  if (Math.abs(c.modelProb - c.implied) > MAX_DISAGREE_PP) return false;
  // Cota nerecitita peste ciclul snapshot: updated_at vechi = linie necitita.
  if (c.oddsAgeMin !== null && c.oddsAgeMin !== undefined && c.oddsAgeMin > MAX_ODDS_AGE_MIN) return false;
  // Cota care nu s-a miscat niciodata la un meci inceput de >15 min e
  // suspecta de a fi pretul pre-meci nere-pretuit (documentatia BSD).
  if (c.neverMoved && (c.minute || 0) > 15) return false;
  return true;
}
function pickPrincipal(cands) {
  const passing = cands.filter(passesGates);
  if (!passing.length) return null;
  passing.sort((a, b) => b.blended - a.blended || a.odds - b.odds);
  return passing[0];
}
function mature(st) {
  if (st.minute >= 15) return true;
  return st.h + st.a > 0 || st.redH + st.redA > 0; // exceptie: gol/rosu devreme, recalculat
}

// ---------- arbitru de prospetime MoviOdds ----------
// API (documentatia moviodds.com/doc, verificata 29.12.2026 + codul vechi
// Dropping Odds din workspace): GET https://moviodds.com/odds?sport=soccer&in_play=1
// cu header X-API-Key. Raspuns {matches:[{id,home,away,league,kickoff_utc,
// in_play,score,polled_at,group_status,quotes:[{group_id,group_name,market_id,
// sel_id,label,side,line,handicap,odds_dec,suspended,phase,ts}]}]}.
// Planul gratuit: 5.000 cereri/luna (UTC), doar liniile principale (rezultat,
// handicap, total, + sansa dubla si GG la fotbal). Cornerele/DNB/gol HT pot
// lipsi din gratuit: atunci alarma pleaca marcata neverificata, nu respinsa.
// In-play: pietele pre-meci (phase "prematch", ex. grup 40) raman suspendate
// la ultimul pret; citim doar phase "inplay" (sau lipsa phase, defensiv).
const TEAM_SUFFIX = new Set(["fc","cf","sc","ac","as","cd","sd","ud","rc","ca","club","de","futbol","football","team","the","fk","sk","if","bk","ff","vfb","vfl","tsv","sv","us","ss","asd","real"]);
function normTeamTokens(name) {
  return String(name || "").toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, "")
    .replace(/[^a-z0-9 ]/g, " ").split(/\s+/).filter((w) => w && !TEAM_SUFFIX.has(w));
}
function teamSimilarity(a, b) {
  const A = normTeamTokens(a), B = normTeamTokens(b);
  if (!A.length || !B.length) return 0;
  if (A.join(" ") === B.join(" ")) return 1;
  const setB = new Set(B), inter = A.filter((w) => setB.has(w)).length;
  if (!inter) return 0;
  // subset complet (ex. "Amarante" vs "Amarante FC" dupa curatare). Dar un
  // token extra scurt (B, II, U21) deosebeste echipa a doua/tineret: nu e
  // aceeasi echipa, similaritate sub pragul de potrivire.
  if (inter === Math.min(A.length, B.length)) {
    const extra = (A.length > B.length ? A : B).filter((w) => !(A.length > B.length ? B : A).includes(w));
    if (extra.some((w) => w.length <= 2 || /^\d+$/.test(w))) return 0.5;
    return 0.9;
  }
  return inter / Math.max(A.length, B.length);
}
function matchMoviDiag(board, m, nowMs) {
  const rows = ((board && board.matches) || []).filter((x) => x && x.in_play !== false &&
    (!x.sport || x.sport === "soccer"));
  let kickMs = m.kickoff ? Date.parse(m.kickoff) : NaN;
  if (!Number.isFinite(kickMs)) kickMs = nowMs - ((m.minute || 0) + 15) * 60000;
  const scored = []; let best = null;
  for (const x of rows) {
    const sh = teamSimilarity(m.home, x.home), sa = teamSimilarity(m.away, x.away);
    if (!best || sh + sa > best.sh + best.sa) best = { home: x.home, away: x.away, sh, sa };
    if (sh < 0.6 || sa < 0.6) continue;
    const ko = x.kickoff_utc ? Date.parse(x.kickoff_utc) : NaN;
    const koDiffMin = Number.isFinite(ko) ? Math.abs(ko - kickMs) / 60000 : null;
    if (koDiffMin !== null && koDiffMin > 90) continue;
    scored.push({ match: x, score: sh + sa, sh, sa, koDiffMin });
  }
  scored.sort((a, b) => b.score - a.score);
  const diag = { boardCount: rows.length, best };
  if (!scored.length) return { found: null, code: "match_not_found", diag };
  if (scored.length > 1 && scored[0].score - scored[1].score < 0.25)
    return { found: null, code: "ambiguous", diag: { ...diag,
      candidates: scored.slice(0, 3).map((c) => c.match.home + " – " + c.match.away) } };
  return { found: scored[0], code: "ok", diag };
}
function matchMoviMatch(board, m, nowMs) { return matchMoviDiag(board, m, nowMs).found; }
// Parsare toleranta + diagnostic. Masuratoare 29.12.2026 20:57: Penafiel–
// Amarante Peste 2,5 a iesit „piata/linia lipsa”, desi mesajul acela apare
// doar dupa ce meciul a fost gasit si scorul a coincis — deci meciul ERA la
// MoviOdds, dar cota nu a fost recunoscuta sau era blocata (suspendata la
// pauza min 45, stale, sau doar rand pre-meci). Documentatia: gratuitul
// include totalul in liniile principale; grupurile de total documentate:
// Goals Over/Under, Alternative Total Goals, Match Goals, Goal Line;
// side "O"/"U" sau "Over"/"Under", line ca string "2.5".
function moviQuoteDiag(match, pick, m) {
  const all = (match.quotes || []).filter((q) => q && num(q.odds_dec) > 1);
  const g = (q) => String(q.group_name || "").toLowerCase().trim();
  const label = (q) => String(q.label || "").trim();
  const groups = [...new Set(all.map((q) => q.group_name || "(fara nume)"))].slice(0, 15);
  const sideOU = (q) => {
    const sd = String(q.side || "").toLowerCase().trim();
    if (["over", "o", "peste", "+"].includes(sd)) return "over";
    if (["under", "u", "sub", "-"].includes(sd)) return "under";
    const lb = label(q).toLowerCase();
    if (/^(over|peste)\b/.test(lb)) return "over";
    if (/^(under|sub)\b/.test(lb)) return "under";
    return null;
  };
  const quoteLine = (q) => {
    for (const v of [q.line, q.handicap]) { const n = num(String(v ?? "").replace(",", ".")); if (n !== null) return n; }
    const mm = label(q).match(/(\d+(?:[.,]\d+)?)\s*$/);
    return mm ? num(mm[1].replace(",", ".")) : null;
  };
  const isHalf = (q) => /half|1st|first|repriza/.test(g(q));
  const marketOf = (q) => {
    const gn = g(q);
    if (/corner/.test(gn)) return isHalf(q) ? "corners_half" : "corners";
    if (/both teams|ambele|btts/.test(gn)) return "gg";
    if (/draw no bet|\bdnb\b/.test(gn)) return "dnb";
    if (/double chance|sansa dubla/.test(gn)) return "dc";
    if (/team total|total.*team|echipa/.test(gn)) return "team_total";
    if (/(goal|total|over\/under)/.test(gn) && !isHalf(q)) return "ou";
    if (/(result|match lines?|money ?line|winner|1x2|to win)/.test(gn) && !isHalf(q)) return "1x2";
    return "other";
  };
  const wantMarket = pick.type === "ah" && pick.line === 0 ? "dnb" : pick.type;
  const inMarket = all.filter((q) => marketOf(q) === wantMarket);
  const diag = { groups, marketQuotes: inMarket.length };
  if (!inMarket.length) return { odds: null, code: "market_missing", diag };
  const sideOk = (q) => {
    if (wantMarket === "ou" || wantMarket === "corners") return sideOU(q) === pick.side;
    if (wantMarket === "gg") return /^(yes|da)$/i.test(label(q)) === (pick.side === "yes") &&
      /^(yes|no|da|nu)$/i.test(label(q));
    const team = pick.side === "home" ? m.home : m.away;
    if (pick.side === "draw") return /^(draw|x|egal)$/i.test(label(q));
    return teamSimilarity(label(q), team) >= 0.6 ||
      label(q).toLowerCase() === (pick.side === "home" ? "home" : "away") ||
      label(q) === (pick.side === "home" ? "1" : "2") ||
      String(q.side || "").toLowerCase() === (pick.side === "home" ? "h" : "a");
  };
  const lineOk = (q) => pick.line === null || pick.line === undefined || pick.type === "ah" ||
    (quoteLine(q) !== null && Math.abs(quoteLine(q) - pick.line) < 0.01);
  diag.lines = [...new Set(inMarket.map(quoteLine).filter((x) => x !== null))].sort((a, b) => a - b);
  const cands = inMarket.filter((q) => sideOk(q) && lineOk(q));
  if (!cands.length) return { odds: null, code: "line_missing", diag };
  const blocked = (q) => q.phase === "prematch" ? "prematch_only"
    : q.suspended ? "suspended"
    : (match.group_status && match.group_status[String(q.group_id)] &&
       match.group_status[String(q.group_id)].stale) ? "stale" : null;
  diag.blocked = [...new Set(cands.map(blocked).filter(Boolean))];
  const usable = cands.filter((q) => !blocked(q));
  if (!usable.length) return { odds: null, code: diag.blocked[0] || "suspended", diag };
  // prefera randul inplay explicit
  usable.sort((a, b) => (b.phase === "inplay") - (a.phase === "inplay"));
  return { odds: num(usable[0].odds_dec), code: "ok",
    diag: { ...diag, group: usable[0].group_name || null, phase: usable[0].phase || null } };
}
function moviQuoteFor(match, pick, m) { return moviQuoteDiag(match, pick, m).odds; }
function arbitruVerdict(bsdOdds, moviOdds) {
  if (!moviOdds) return { status: "unverified", reason: "piata lipsa la MoviOdds" };
  const ratio = bsdOdds / moviOdds;
  const impliedDiffPp = Math.round((1 / moviOdds - 1 / bsdOdds) * 1000) / 10;
  if (ratio > MOVI_MAX_RATIO || impliedDiffPp > MOVI_MAX_IMPLIED_PP * 100)
    return { status: "rejected", moviOdds, ratio: Math.round(ratio * 1000) / 1000,
      impliedDiffPp, reason: "cota BSD veche fata de MoviOdds" };
  return { status: "verified", moviOdds, ratio: Math.round(ratio * 1000) / 1000, impliedDiffPp };
}
function moviMonth(nowMs) { return new Date(nowMs).toISOString().slice(0, 7); } // luna UTC, ca planul
function moviBudgetState(st, nowMs) {
  st.movi = st.movi || { month: null, used: 0, warnedMonth: null, verified: 0, rejected: 0, unverified: 0 };
  const month = moviMonth(nowMs);
  if (st.movi.month !== month) st.movi = { month, used: 0, warnedMonth: null,
    verified: st.movi.verified || 0, rejected: st.movi.rejected || 0, unverified: st.movi.unverified || 0 };
  return st.movi;
}
// O singura cerere per rulare (reutilizata la mai multe alarme in acelasi
// minut), deci cel mult o cerere per alarma. Contor lunar in KV, frana 4.800.
async function fetchMoviBoard(env, st, nowMs, cache) {
  if (cache.board !== undefined) return cache;
  const budget = moviBudgetState(st, nowMs);
  if (budget.used >= MOVI_MONTH_BRAKE) {
    cache.board = null; cache.reason = "buget MoviOdds epuizat luna asta";
    if (budget.warnedMonth !== budget.month) { budget.warnedMonth = budget.month; cache.warnBudget = true; }
    return cache;
  }
  budget.used++; cache.requestMade = true;
  try {
    const r = await fetch("https://moviodds.com/odds?sport=soccer&in_play=1", {
      headers: { "X-API-Key": String(env.MOVIODDS_API_KEY || "").trim(),
        Accept: "application/json", "Accept-Encoding": "gzip" },
    });
    if (!r.ok) { cache.board = null; cache.reason = "MoviOdds HTTP " + r.status; return cache; }
    const data = await r.json();
    if (data && data.warming) { cache.board = null; cache.reason = "MoviOdds se incalzeste"; return cache; }
    cache.board = data; cache.reason = null;
  } catch (e) { cache.board = null; cache.reason = "eroare retea MoviOdds"; }
  return cache;
}
async function arbitrate(env, st, m, pick, state, nowMs, cache) {
  const budget = moviBudgetState(st, nowMs);
  const done = (v) => { budget[v.status] = (budget[v.status] || 0) + 1; return v; };
  if (!env.MOVIODDS_API_KEY || !String(env.MOVIODDS_API_KEY).trim())
    return done({ status: "unverified", code: "inactive",
      reason: "arbitru inactiv (fara secret MOVIODDS_API_KEY)" });
  await fetchMoviBoard(env, st, nowMs, cache);
  if (!cache.board) return done({ status: "unverified", code: "unavailable",
    reason: cache.reason || "MoviOdds indisponibil" });
  const md = matchMoviDiag(cache.board, m, nowMs);
  if (!md.found) return done({ status: "unverified", code: md.code, diag: md.diag,
    reason: md.code === "ambiguous" ? "potrivire ambigua la MoviOdds"
      : "meci negasit la MoviOdds (" + md.diag.boardCount + " meciuri live pe tabla)" });
  const mm = md.found.match;
  const scoreM = /^(\d+)-(\d+)$/.exec(String(mm.score || "").trim());
  if (scoreM && (+scoreM[1] !== state.h || +scoreM[2] !== state.a))
    return done({ status: "rejected", code: "score_mismatch", moviMatch: mm.home + " – " + mm.away,
      reason: "scor diferit BSD " + state.h + "-" + state.a + " vs MoviOdds " + mm.score });
  const qd = moviQuoteDiag(mm, pick, m);
  const v = arbitruVerdict(pick.odds, qd.odds);
  v.moviMatch = mm.home + " – " + mm.away;
  v.code = qd.code; v.diag = qd.diag;
  if (v.status === "unverified") {
    const lineTxt = pick.line !== null && pick.line !== undefined
      ? String(pick.line).replace(".", ",") : "";
    v.reason = {
      market_missing: "meci gasit la MoviOdds, piata lipsa (grupuri: " +
        (qd.diag.groups.slice(0, 6).join(", ") || "niciunul") + ")",
      line_missing: "meci gasit la MoviOdds, linia " + lineTxt + " lipsa (linii: " +
        (qd.diag.lines.map((x) => String(x).replace(".", ",")).join("/") || "niciuna") + ")",
      suspended: "linia exista la MoviOdds dar e suspendata acum",
      stale: "linia exista la MoviOdds dar e stale (neconfirmata de 30+ min)",
      prematch_only: "doar cota pre-meci la MoviOdds, fara linie live",
    }[qd.code] || "piata/linia lipsa la MoviOdds";
  }
  return done(v);
}

// ---------- mesaje (acelasi format ca Modulul Live Multisport) ----------
const FRAME_ALERT_TOP = "┏" + "━".repeat(20);
const FRAME_ALERT_BOT = "┗" + "━".repeat(20);
const FRAME_REPORT_TOP = "╔" + "═".repeat(20);
const FRAME_REPORT_BOT = "╚" + "═".repeat(20);
function frameAlert(t) { return FRAME_ALERT_TOP + "\n" + t + "\n" + FRAME_ALERT_BOT; }
function frameReport(t) { return FRAME_REPORT_TOP + "\n" + t + "\n" + FRAME_REPORT_BOT; }
function alertText(m, c, st, nowMs) {
  return frameAlert([
    "⚽ " + m.home + " – " + m.away + "  [BSD]",
    (m.competition ? m.competition + " · " : "") + "min " + st.minute + " · " + st.h + "-" + st.a,
    "",
    "🎯 Selectie: " + c.label,
    "💰 Cota live BSD: " + c.odds.toFixed(2).replace(".", ",") + " (" + c.company + ")" +
      (c.oddsAgeMin !== null ? ", observata acum ~" + c.oddsAgeMin + " min" : "") +
      " — verifica cota pe Superbet inainte",
    ...(c.arbitru ? [c.arbitru.status === "verified"
      ? "🛡️ Arbitru MoviOdds: BSD " + c.odds.toFixed(2).replace(".", ",") + " · MoviOdds " +
        c.arbitru.moviOdds.toFixed(2).replace(".", ",") + ", verificata acum"
      : "🛡️ Cota neverificata MoviOdds (" + (c.arbitru.reason || "fara verificare") + ")"] : []),
    "📊 Sansa estimata: " + Math.round(c.blended * 100) + "% (model " + Math.min(97, Math.round(c.modelProb * 100)) +
      "%, piata " + Math.round(c.implied * 100) + "%, dezacord " +
      (c.disagreePp !== undefined ? String(c.disagreePp).replace(".", ",") : "?") +
      "pp — dezacord mare = risc de cota veche)",
    "🧭 De ce: " + c.reason,
    "🕐 Alerta: " + fmtTimeRO(nowMs) + " RO · exercitiu pe hartie, fara promisiune de profit",
  ].join("\n"));
}
let lastTelegramError = "";
async function sendTelegram(env, text) {
  if (!env.TELEGRAM_BOT_TOKEN || !env.TELEGRAM_CHAT_ID) { lastTelegramError = "secrete lipsa"; return false; }
  try {
    const r = await fetch("https://api.telegram.org/bot" + String(env.TELEGRAM_BOT_TOKEN).trim() + "/sendMessage", {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ chat_id: String(env.TELEGRAM_CHAT_ID).trim(), text, disable_web_page_preview: true }),
    });
    const d = await r.json().catch(() => null);
    if (!(d && d.ok)) lastTelegramError = "Telegram " + r.status + ": " + ((d && d.description) || "raspuns necunoscut");
    return !!(d && d.ok);
  } catch (e) { lastTelegramError = "eroare retea: " + e.message; return false; }
}
async function loadState(env) {
  try { const raw = await env.STATE.get("state"); if (raw) return JSON.parse(raw); } catch (e) { /* stare noua */ }
  return { log: [], notified: {}, counter: {}, reportDay: null, status: {}, errors: [],
    calib: { expected: 0, actual: 0, n: 0, brier: 0, bands: {} } };
}
async function saveState(env, st) { await env.STATE.put("state", JSON.stringify(st)); }

// ---------- dedup alarme (reparatie 29.12.2026) ----------
// Bug: Forest Green-Solihull „Peste 3,5” trimisa de 4 ori (22:03-22:06), dar
// jurnalul avea o singura inregistrare. Cauza: marcajul de dedup traia doar
// in cheia mare „state”, scrisa abia la finalul rularii; KV e eventually
// consistent, deci rularea din minutul urmator citea starea veche, fara
// marcaj, si retrimitea, suprascriind jurnalul din snapshotul vechi.
// Reparatie in straturi:
//  1. cheie KV separata per alarma (sent:<dedupKey>), REVENDICATA inainte de
//     trimiterea Telegram (fail-closed: daca revendicarea esueaza, nu trimitem);
//     la esec Telegram revendicarea se sterge, ca alarma sa poata pleca mai tarziu;
//  2. cache in memorie pe izolatul Worker (prinde rulari consecutive/suprapuse
//     pe acelasi izolat chiar daca KV inca nu a propagat scrierea);
//  3. starea principala salvata imediat dupa fiecare trimitere, nu la final;
//  4. dedup verificat si in jurnal (st.log), nu doar in st.notified.
// Limita cinstita: KV nu ofera consistenta tare; doua rulari paralele pe
// izolate diferite, in aceeasi secunda, pot inca trece ambele de verificare.
// Consistenta tare ar cere Durable Objects (instalare mai complicata).
const SENT_CACHE = new Map(); // dedupKey -> {t, rejected?, pending?}
const SENT_TTL_SEC = 48 * 3600;
function dedupKeyFor(eventId, pick) {
  return "bsd:" + eventId + "|" + pick.type + "|" + pick.side + "|" + (pick.line ?? "");
}
function sentKvKey(dedupKey) { return "sent:" + dedupKey; }
async function sentMark(env, dedupKey) {
  const cached = SENT_CACHE.get(dedupKey);
  if (cached) return cached;
  const raw = await env.STATE.get(sentKvKey(dedupKey)); // eroare = fail-closed (prinsa per meci)
  if (!raw) return null;
  let mark; try { mark = JSON.parse(raw); } catch (e) { mark = { t: 0 }; }
  SENT_CACHE.set(dedupKey, mark);
  return mark;
}
async function claimSent(env, dedupKey, mark) {
  SENT_CACHE.set(dedupKey, mark);
  await env.STATE.put(sentKvKey(dedupKey), JSON.stringify(mark), { expirationTtl: SENT_TTL_SEC });
}
async function releaseSent(env, dedupKey) {
  SENT_CACHE.delete(dedupKey);
  try { await env.STATE.delete(sentKvKey(dedupKey)); } catch (e) { /* expira singura */ }
}
function pruneSentCache(nowMs) {
  for (const [k, v] of SENT_CACHE) if (nowMs - (v.t || 0) > SENT_TTL_SEC * 1000) SENT_CACHE.delete(k);
}
// Alarmele deja trimise pe un meci, din notified + jurnal (jurnalul supravietuieste
// curatarii notified si e a doua sursa de adevar pentru regula max 2/meci).
function sentForMatch(st, eventId) {
  const key = "bsd:" + eventId;
  const byKey = new Map();
  for (const [k, v] of Object.entries(st.notified || {}))
    if (k.startsWith(key + "|") && !v.rejected) byKey.set(k, { key: k, type: k.split("|")[1], t: v.t });
  for (const e of st.log || []) {
    if (String(e.eventId) !== String(eventId)) continue;
    const k = dedupKeyFor(e.eventId, e);
    if (!byKey.has(k)) byKey.set(k, { key: k, type: e.type, t: e.t });
  }
  return [...byKey.values()];
}

// ---------- decontare ----------
function settleEntry(entry, info, incidents, cornersTotal) {
  if (!info || info.status !== "finished") return null;
  const h = num(info.home_score), a = num(info.away_score);
  if (h === null || a === null) return null;
  const s = entry.settle, odds = entry.odds;
  const res = (r) => ({ result: r, profit: r === "win" ? odds - 1 : r === "loss" ? -1 : 0 });
  if (s.kind === "1x2") return res(s.side === "home" ? (h > a ? "win" : "loss") : s.side === "away" ? (a > h ? "win" : "loss") : (h === a ? "win" : "loss"));
  if (s.kind === "ah") { // DNB linia 0
    const margin = (s.side === "home" ? h - a : a - h);
    return res(margin > 0 ? "win" : margin < 0 ? "loss" : "push");
  }
  if (s.kind === "ou") return res((s.side === "over") === (h + a > s.line) ? "win" : "loss");
  if (s.kind === "gg") return res((s.side === "yes") === (h > 0 && a > 0) ? "win" : "loss");
  if (s.kind === "htgoal") {
    const goals = (incidents || []).filter((i) => i.type === "goal");
    if (!goals.length && h + a > 0) return null; // fara cronologie nu decontam
    return res(goals.some((g) => (num(g.minute) || 99) <= 45) ? "win" : "loss");
  }
  if (s.kind === "corners") {
    if (cornersTotal === null || cornersTotal === undefined) return null;
    return res((s.side === "over") === (cornersTotal > s.line) ? "win" : "loss");
  }
  return null;
}
function summarize(entries) {
  const settled = entries.filter((e) => e.result && e.result !== "void");
  const wins = settled.filter((e) => e.result === "win").length;
  const profit = settled.reduce((s, e) => s + (e.profit || 0), 0);
  return { n: settled.length, wins, profit, roi: settled.length ? profit / settled.length * 100 : 0 };
}
function blockMark(e) {
  if (!e.result) return "⏳";
  if (e.result === "win") return "✓";
  if (e.result === "loss") return "✗";
  return "➖";
}
function ensureSeq(st) {
  st.log = st.log || [];
  if (!Number.isFinite(st.totalNotified)) st.totalNotified = st.log.length;
  if (!Number.isFinite(st.lastBlockReported)) st.lastBlockReported = 0;
  st.log.forEach((e, i) => { if (!Number.isFinite(e.seq)) e.seq = st.totalNotified - st.log.length + i + 1; });
  return st;
}
function blockDue(st, nowMs) {
  ensureSeq(st); pruneSentCache(nowMs);
  const block = st.lastBlockReported + 1;
  const start = (block - 1) * BLOCK_SIZE + 1, end = block * BLOCK_SIZE;
  if (st.totalNotified < end) return null;
  const entries = st.log.filter((e) => e.seq >= start && e.seq <= end).sort((a, b) => a.seq - b.seq);
  if (entries.length < BLOCK_SIZE) return { block, start, end, entries, skip: true };
  const pending = entries.filter((e) => !e.result);
  if (pending.length && !pending.some((e) => nowMs - e.t > BLOCK_WAIT_MS)) return null;
  return { block, start, end, entries, skip: false };
}
function entryLine(e, prefix) {
  const fmt = (x, d) => x.toFixed(d).replace(".", ",");
  return [blockMark(e) + " " + prefix + " ⚽ " + e.home + " – " + e.away + (e.finalScore ? " (" + e.finalScore + ")" : ""),
    "    " + e.label + " @" + fmt(e.odds, 2) + (!e.result ? " · inca nedecontata" : e.result === "push" ? " · rambursat" : "")];
}
function blockReportText(st, due) {
  const fmt = (x, d) => x.toFixed(d).replace(".", ",");
  const lines = ["📋 [BSD] Bilanț alarme " + due.start + "–" + due.end + " (exercițiu pe hârtie)", ""];
  for (const e of due.entries) lines.push(...entryLine(e, e.seq + "."));
  const b = summarize(due.entries);
  const pending = due.entries.filter((e) => !e.result).length;
  lines.push("", "Blocul " + due.start + "–" + due.end + ": " + b.wins + "/" + BLOCK_SIZE + " câștigate" +
    (pending ? " (" + pending + " în așteptare)" : "") + ", profit flat " + fmt(b.profit, 2) + " u, ROI " + fmt(b.roi, 1) + "%");
  const cum = summarize(st.log.filter((e) => e.seq <= due.end));
  lines.push("Cumulat (1–" + due.end + "): " + cum.wins + "/" + cum.n + " câștigate, profit flat " +
    fmt(cum.profit, 2) + " u, ROI " + fmt(cum.roi, 1) + "%");
  const strong = summarize(due.entries.filter((e) => Math.abs(e.momentum || 0) >= MOMENTUM_STRONG));
  if (strong.n) lines.push("Cu momentum puternic (|m|≥" + MOMENTUM_STRONG + "): " + strong.wins + "/" + strong.n +
    ", ROI " + fmt(strong.roi, 1) + "%");
  lines.push("Eșantion mic = fără concluzii, doar măsurare. Fără promisiune de profit.");
  return frameReport(lines.join("\n"));
}
function prevDay(day) { const d = new Date(day + "T12:00:00Z"); d.setUTCDate(d.getUTCDate() - 1); return d.toISOString().slice(0, 10); }
function entryDayRO(e) { return e.dayRO || roParts(new Date(e.t)).day; }
function dailyDue(st, nowMs) {
  const { day, hour, minute } = roParts(new Date(nowMs));
  const t = hour * 60 + minute, last = st.lastEodReportDate || null;
  if (t > 23 * 60 + 30) return last === day ? null : { day };
  const yesterday = prevDay(day);
  if (last && last >= yesterday) return null;
  const wasRunning = last || (st.status && st.status.day === yesterday) ||
    (st.log || []).some((e) => entryDayRO(e) === yesterday);
  return wasRunning ? { day: yesterday } : null;
}
function dailyReportTexts(st, day) {
  const fmt = (x, d) => x.toFixed(d).replace(".", ",");
  const entries = (st.log || []).filter((e) => entryDayRO(e) === day)
    .sort((a, b) => (a.seq || 0) - (b.seq || 0) || a.t - b.t);
  const head = "🌙 [BSD] Bilanț de sfârșit de zi — " + day + " (exercițiu pe hârtie)";
  if (!entries.length) return [frameReport(head + "\n\nAzi nicio alarmă. Sistemul a rulat, porțile n-au fost trecute de nicio selecție.")];
  const lines = [head, ""];
  entries.forEach((e, i) => lines.push(...entryLine(e, (i + 1) + ". (#" + e.seq + ")")));
  const d = summarize(entries);
  const pending = entries.filter((e) => !e.result).length;
  lines.push("", "Ziua " + day + ": " + d.wins + "/" + entries.length + " câștigate" +
    (pending ? " (" + pending + " în așteptare ⏳)" : "") + ", profit flat " + fmt(d.profit, 2) +
    " u, ROI " + fmt(d.roi, 1) + "%" + (pending ? " (pe cele " + d.n + " decontate)" : ""));
  const cum = summarize(st.log || []);
  lines.push("Cumulat general: " + cum.wins + "/" + cum.n + " câștigate, profit flat " +
    fmt(cum.profit, 2) + " u, ROI " + fmt(cum.roi, 1) + "%");
  lines.push("Eșantion mic = fără concluzii, doar măsurare. Fără promisiune de profit.");
  const chunks = []; let cur = "";
  for (const line of lines) {
    if (cur && cur.length + line.length + 1 > 3800) { chunks.push(cur); cur = line; }
    else cur = cur ? cur + "\n" + line : line;
  }
  if (cur) chunks.push(cur);
  return chunks.map((c, i) => frameReport(c + (chunks.length > 1 ? "\n(partea " + (i + 1) + "/" + chunks.length + ")" : "")));
}
async function maybeSendDaily(env, st, nowMs, summary) {
  const due = dailyDue(st, nowMs);
  if (!due) return false;
  for (const text of dailyReportTexts(st, due.day)) {
    if (!(await sendTelegram(env, text))) {
      summary.errors.push("Telegram a esuat la bilantul de sfarsit de zi " + due.day + " (reincercam)");
      return false;
    }
  }
  st.lastEodReportDate = due.day; summary.dailyReport = due.day;
  return true;
}
function reportText(st, dayRO) {
  const fmt = (x, d) => x.toFixed(d).replace(".", ",");
  const all = summarize(st.log);
  const lines = ["📋 [BSD] Raport zilnic (exercițiu pe hârtie)", "",
    "Cumulat: " + all.wins + "/" + all.n + " câștigate, profit flat " + fmt(all.profit, 2) +
    " u, ROI " + fmt(all.roi, 1) + "%"];
  const byType = {};
  for (const e of st.log) if (e.result) (byType[e.type] = byType[e.type] || []).push(e);
  for (const t in byType) { const s = summarize(byType[t]);
    lines.push("· tip " + t + ": " + s.wins + "/" + s.n + ", ROI " + fmt(s.roi, 1) + "%"); }
  const strong = summarize(st.log.filter((e) => Math.abs(e.momentum || 0) >= MOMENTUM_STRONG));
  const weak = summarize(st.log.filter((e) => Math.abs(e.momentum || 0) < MOMENTUM_STRONG));
  if (strong.n || weak.n) lines.push("Momentum puternic: " + strong.wins + "/" + strong.n +
    " · momentum slab: " + weak.wins + "/" + weak.n + " (validare momentum, separat)");
  const cal = st.calib || { expected: 0, actual: 0, n: 0, brier: 0, bands: {} };
  if (cal.n) {
    lines.push("Calibrare: " + cal.n + " predicții, așteptat " + fmt(cal.expected, 1) +
      " câștiguri, real " + cal.actual + ", factor " + fmt(calibrationFactor(cal), 2) +
      ", Brier " + fmt(cal.brier / cal.n, 3));
    for (const band of Object.keys(cal.bands || {}).sort()) {
      const b = cal.bands[band];
      if (b.n) lines.push("· minut " + band + ": n=" + b.n + ", Brier " + fmt(b.brier / b.n, 3));
    }
  }
  lines.push("", "În așteptare decontare: " + st.log.filter((e) => !e.result).length +
    ". Eșantion mic = fără concluzii, doar măsurare.");
  return frameReport(lines.join("\n"));
}

// ---------- rularea principala ----------
const VIRTUAL = /esoccer|e-soccer|efootball|virtual/i;
const YOUTH = /\bU1[4-9]\b|\bU2[0-3]\b|under[- ]?(1[4-9]|2[0-3])\b|youth/i;
async function runOnce(env, nowMs, opts) {
  opts = opts || {};
  reqCount = 0;
  const now = new Date(nowMs);
  const { day, hour } = roParts(now);
  const st = await loadState(env);
  st.log = st.log || []; st.notified = st.notified || {}; st.counter = st.counter || {};
  st.status = st.status || {}; st.errors = st.errors || [];
  st.calib = st.calib || { expected: 0, actual: 0, n: 0, brier: 0, bands: {} };
  ensureSeq(st);
  const summary = { at: now.toISOString(), live: 0, notified: 0, settled: 0, errors: [] };
  let dirty = false;
  if (!opts.force && !inWindow(now)) {
    if (!opts.dryRun && await maybeSendDaily(env, st, nowMs, summary)) await saveState(env, st);
    summary.last = "pauza (" + fmtTimeRO(nowMs) + " RO), nicio cerere consumata" +
      (summary.dailyReport ? "; bilant de sfarsit de zi trimis (" + summary.dailyReport + ")" : "");
    return summary;
  }
  if (st.counter.day !== day) { st.counter = { day, used: 0, flushed: 0, warnedDay: null }; dirty = true; }
  const epochMin = Math.floor(nowMs / 60000);
  if (st.counter.used >= BSD_DAY_BRAKE && !opts.force) {
    if (st.counter.warnedDay !== day) {
      st.counter.warnedDay = day; dirty = true;
      await sendTelegram(env, "⚠️ [BSD] Am trecut de " + BSD_DAY_BRAKE +
        " cereri BSD azi, trec la scanare la 3 minute pana maine, ca sa nu depasim limita gratuita.");
    }
    if (epochMin % 3 !== 0) {
      summary.last = "frana BSD activa (" + st.counter.used + " cereri azi), scanare la 3 minute";
      if (dirty) await saveState(env, st);
      return summary;
    }
  }
  const calibFactor = calibrationFactor(st.calib);
  let live = [];
  try {
    const d = await bsdFetch(env, "events/live/", { limit: 200 });
    live = (d.results || d.events || (Array.isArray(d) ? d : [])).map(normEvent);
  } catch (e) { summary.errors.push("live: " + e.message); }
  summary.live = live.length;
  let statsUsed = 0, newBases = 0, notifSent = 0;
  const moviCache = {}; // o cerere MoviOdds per rulare, reutilizata
  moviBudgetState(st, nowMs);
  for (const m of live) {
    if (statsUsed >= MAX_STATS_PER_RUN || notifSent >= MAX_NOTIF_PER_RUN || reqCount >= MAX_REQ_PER_RUN - 2) break;
    try {
      if (!m.id || VIRTUAL.test(m.competition) || YOUTH.test(m.competition + " " + m.home + " " + m.away)) continue;
      if (m.minute < 8 && m.h + m.a === 0) continue; // prea devreme, fara eveniment
      let base = null;
      try { const raw = await env.STATE.get("base:" + m.id); if (raw) base = JSON.parse(raw); } catch (e) { /* recalculam */ }
      if (!base) {
        if (newBases >= MAX_NEW_BASES_PER_RUN || reqCount > MAX_REQ_PER_RUN - 8) continue;
        base = await buildBase(env, m);
        newBases++;
        await env.STATE.put("base:" + m.id, JSON.stringify(base), { expirationTtl: 86400 });
      }
      const statsData = await bsdFetch(env, "events/" + m.id + "/stats/");
      statsUsed++;
      const state = parseStats(statsData, m);
      if (!mature(state)) continue;
      const cands = footballCandidates(m, base, state, calibFactor);
      if (Math.max(...cands.map((c) => c.modelProb), 0) < 0.60) continue; // pre-filtru ieftin
      const oddsData = await bsdFetch(env, "odds/", { event_id: m.id, is_live: "true", limit: 200 });
      const markets = parseBsdOdds(oddsData.results || oddsData.odds || []);
      const pick = pickPrincipal(attachOdds(cands, markets, state, nowMs));
      if (!pick) continue;
      const dedupKey = dedupKeyFor(m.id, pick);
      if (st.notified[dedupKey]) continue;
      if (await sentMark(env, dedupKey)) continue; // cheie separata + cache, nu doar starea mare
      const perMatch = sentForMatch(st, m.id);
      if (perMatch.some((x) => x.key === dedupKey)) continue; // aceeasi selectie, niciodata de doua ori
      if (perMatch.length >= MAX_NOTIF_PER_MATCH) continue;
      if (perMatch.length === 1) {
        if (nowMs - perMatch[0].t < 20 * 60000) continue;
        if (perMatch[0].type === pick.type) continue;
      }
      if (opts.dryRun) {
        summary.dryPicks = summary.dryPicks || [];
        summary.dryPicks.push({ match: m.home + " – " + m.away, label: pick.label, odds: pick.odds,
          blended: Math.round(pick.blended * 100), model: Math.round(pick.modelProb * 100),
          oddsAgeMin: pick.oddsAgeMin, disagreePp: pick.disagreePp });
        continue;
      }
      // Arbitru de prospetime: o verificare MoviOdds inainte de trimitere.
      pick.arbitru = await arbitrate(env, st, m, pick, state, nowMs, moviCache);
      dirty = true; // contorul lunar / statisticile arbitru se salveaza
      if (moviCache.warnBudget && !moviCache.warned) {
        moviCache.warned = true;
        await sendTelegram(env, "⚠️ [BSD] Bugetul MoviOdds de " + MOVI_MONTH_BRAKE +
          " cereri luna asta e atins; arbitrul e oprit pana luna viitoare, alarmele pleaca neverificate.");
      }
      if (pick.arbitru.status === "rejected") {
        st.notified[dedupKey] = { t: nowMs, rejected: true }; // nu re-verificam in fiecare minut
        try { await claimSent(env, dedupKey, { t: nowMs, rejected: true }); }
        catch (e) { summary.errors.push("dedup respins nesalvat " + m.home + ": " + e.message); }
        st.arbitruLog = st.arbitruLog || [];
        st.arbitruLog.push({ t: nowMs, dayRO: day, home: m.home, away: m.away, label: pick.label,
          bsdOdds: pick.odds, moviOdds: pick.arbitru.moviOdds ?? null,
          ratio: pick.arbitru.ratio ?? null, impliedDiffPp: pick.arbitru.impliedDiffPp ?? null,
          reason: pick.arbitru.reason, code: pick.arbitru.code || null,
          diag: pick.arbitru.diag || null, moviMatch: pick.arbitru.moviMatch || null,
          minute: state.minute, score: state.h + "-" + state.a });
        if (st.arbitruLog.length > 100) st.arbitruLog = st.arbitruLog.slice(-100);
        summary.arbitruRejected = (summary.arbitruRejected || 0) + 1;
        try { await saveState(env, st); } catch (e) { /* cheia sent: protejeaza dedup-ul */ }
        continue;
      }
      // Revendicare INAINTE de trimitere: daca scrierea dedup esueaza, nu
      // trimitem (fail-closed anti-duplicat). Re-verificam chiar inainte,
      // pentru rulari suprapuse care au trecut de prima verificare.
      if (await sentMark(env, dedupKey)) continue;
      await claimSent(env, dedupKey, { t: nowMs, pending: true });
      const ok = await sendTelegram(env, alertText(m, pick, state, nowMs));
      if (!ok) {
        await releaseSent(env, dedupKey); // eliberam, ca alarma sa poata pleca la rularea urmatoare
        summary.errors.push("Telegram a esuat la " + m.home + " – " + m.away + " (reincercam)"); continue;
      }
      try { await claimSent(env, dedupKey, { t: nowMs }); } catch (e) { /* cache-ul in memorie ramane */ }
      st.notified[dedupKey] = { t: nowMs };
      if (pick.arbitru && pick.arbitru.status === "unverified") {
        st.arbitruLog = st.arbitruLog || [];
        st.arbitruLog.push({ t: nowMs, dayRO: day, home: m.home, away: m.away, label: pick.label,
          status: "unverified", bsdOdds: pick.odds, moviOdds: null,
          reason: pick.arbitru.reason, code: pick.arbitru.code || null,
          diag: pick.arbitru.diag || null, moviMatch: pick.arbitru.moviMatch || null,
          minute: state.minute, score: state.h + "-" + state.a });
        if (st.arbitruLog.length > 100) st.arbitruLog = st.arbitruLog.slice(-100);
      }
      st.totalNotified++;
      st.log.push({ seq: st.totalNotified, t: nowMs, dayRO: day, eventId: m.id,
        home: m.home, away: m.away, competition: m.competition, type: pick.type, side: pick.side,
        line: pick.line ?? null, label: pick.label, odds: pick.odds, company: pick.company,
        oddsAgeMin: pick.oddsAgeMin, disagreePp: pick.disagreePp ?? null,
        implied: Math.round(pick.implied * 1000) / 1000, neverMoved: pick.neverMoved === true,
        minute: state.minute, momentum: Math.round(state.momentum * 100) / 100,
        prob: Math.round(pick.blended * 1000) / 1000, modelProb: Math.round(pick.modelProb * 1000) / 1000,
        moviStatus: pick.arbitru ? pick.arbitru.status : null,
        moviOdds: pick.arbitru && pick.arbitru.moviOdds ? pick.arbitru.moviOdds : null,
        moviReason: pick.arbitru && pick.arbitru.reason ? pick.arbitru.reason : null,
        moviCode: pick.arbitru ? pick.arbitru.code || null : null,
        moviDiag: pick.arbitru ? pick.arbitru.diag || null : null,
        settle: pick.settle, result: null, profit: null });
      if (st.log.length > LOG_MAX) {
        const reportedUpTo = st.lastBlockReported * BLOCK_SIZE;
        let excess = st.log.length - LOG_MAX;
        st.log = st.log.filter((e) => excess <= 0 || e.seq > reportedUpTo || (excess--, false));
      }
      notifSent++; summary.notified++; dirty = true;
      // Salvare imediata, nu la finalul rularii: daca rularea moare dupa
      // trimitere, jurnalul si marcajul raman persistate.
      try { await saveState(env, st); }
      catch (e) { summary.errors.push("stare nesalvata dupa trimitere " + m.home + ": " + e.message); }
    } catch (e) { summary.errors.push("meci " + m.home + ": " + e.message); }
  }
  // decontare + calibrare
  let settleChecks = 0;
  for (const entry of st.log) {
    if (settleChecks >= 6 || reqCount >= MAX_REQ_PER_RUN - 1) break;
    if (entry.result || !entry.eventId) continue;
    const ageMin = (nowMs - entry.t) / 60000;
    if (ageMin < 100) continue;
    if (ageMin > 3 * 24 * 60) { entry.result = "void"; entry.profit = 0; dirty = true; continue; }
    try {
      const info = await bsdFetch(env, "events/" + entry.eventId + "/");
      settleChecks++;
      if (info.status !== "finished") continue;
      let incidents = null, cornersTotal = null;
      if (entry.settle.kind === "htgoal") {
        const d = await bsdFetch(env, "events/" + entry.eventId + "/incidents/");
        incidents = Array.isArray(d) ? d : d.incidents || d.results || [];
      }
      if (entry.settle.kind === "corners") {
        const s = parseStats(await bsdFetch(env, "events/" + entry.eventId + "/stats/"), normEvent(info));
        cornersTotal = s.cornersH + s.cornersA;
      }
      const r = settleEntry(entry, info, incidents, cornersTotal);
      if (r) {
        entry.result = r.result; entry.profit = Math.round(r.profit * 1000) / 1000;
        entry.finalScore = info.home_score + "-" + info.away_score;
        summary.settled++; dirty = true;
        if (r.result === "win" || r.result === "loss") {
          const hit = r.result === "win" ? 1 : 0;
          st.calib.expected += entry.prob; st.calib.actual += hit; st.calib.n++;
          st.calib.brier += (entry.prob - hit) ** 2;
          const band = minuteBand(entry.minute || 0);
          const b = st.calib.bands[band] = st.calib.bands[band] || { n: 0, brier: 0 };
          b.n++; b.brier += (entry.prob - hit) ** 2;
        }
      }
    } catch (e) { summary.errors.push("decontare: " + e.message); }
  }
  if (!opts.dryRun) {
    let due;
    while ((due = blockDue(st, nowMs))) {
      if (due.skip) { st.lastBlockReported = due.block; dirty = true; continue; }
      if (!(await sendTelegram(env, blockReportText(st, due)))) {
        summary.errors.push("Telegram a esuat la bilantul " + due.start + "-" + due.end); break;
      }
      st.lastBlockReported = due.block; dirty = true;
      summary.blockReport = due.start + "-" + due.end;
    }
    if (await maybeSendDaily(env, st, nowMs, summary)) dirty = true;
    if (hour >= 9 && st.reportDay !== day && st.log.length > 0) {
      if (await sendTelegram(env, reportText(st, day))) { st.reportDay = day; dirty = true; summary.report = true; }
    }
  }
  for (const k in st.notified) if (nowMs - st.notified[k].t > 48 * 3600 * 1000) delete st.notified[k];
  st.counter.used += reqCount;
  summary.requests = reqCount; summary.counterUsed = st.counter.used;
  summary.last = "OK · Fotbal BSD " + summary.live + " live · " + summary.notified +
    " notificari · " + summary.settled + " decontari · " + reqCount + " cereri BSD" +
    (summary.arbitruRejected ? " · " + summary.arbitruRejected + " respinse de arbitru MoviOdds" : "");
  st.status = { at: summary.at, last: summary.last, counterUsed: st.counter.used, day };
  if (summary.errors.length) st.errors = [...summary.errors, ...(st.errors || [])].slice(0, 10);
  const statusAge = st.statusWrittenAt ? nowMs - st.statusWrittenAt : Infinity;
  if (dirty || st.counter.used - (st.counter.flushed || 0) >= 50 || statusAge > 10 * 60000) {
    st.counter.flushed = st.counter.used; st.statusWrittenAt = nowMs;
    await saveState(env, st); summary.kvWrite = true;
  }
  return summary;
}
function esc(s) { return String(s ?? "").replace(/&/g, "&amp;").replace(/</g, "&lt;"); }
export default {
  async scheduled(event, env, ctx) { ctx.waitUntil(runOnce(env, Date.now()).catch(() => {})); },
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname === "/test") {
      const ok = await sendTelegram(env,
        "✅ Modul Live BSD: test reusit. Alertele live pe date BSD (exercitiu pe hartie) vor veni in chatul asta separat.");
      return new Response(ok ? "Mesaj de test trimis pe Telegram. Verifica chatul cu botul nou."
        : "Trimiterea a esuat. Motiv Telegram: " + lastTelegramError +
          " — verifica TELEGRAM_BOT_TOKEN (botul nou), TELEGRAM_CHAT_ID si ca ai apasat Start.",
        { headers: { "Content-Type": "text/plain; charset=utf-8" } });
    }
    if (url.pathname === "/log") {
      const st = await loadState(env);
      return new Response(JSON.stringify(st.log || [], null, 1),
        { headers: { "Content-Type": "application/json; charset=utf-8" } });
    }
    if (url.pathname === "/arbitru-log") {
      const st = await loadState(env);
      return new Response(JSON.stringify(st.arbitruLog || [], null, 1),
        { headers: { "Content-Type": "application/json; charset=utf-8" } });
    }
    const st = await loadState(env);
    const s = st.status || {};
    const sum = summarize(st.log || []);
    const cal = st.calib || { n: 0, expected: 0, actual: 0, brier: 0 };
    const html = "<!doctype html><html lang='ro'><head><meta charset='utf-8'>" +
      "<meta name='viewport' content='width=device-width,initial-scale=1'>" +
      "<title>Modul Live BSD — status</title></head><body style='font-family:system-ui;max-width:640px;margin:24px auto;padding:0 16px'>" +
      "<h2>Modul Live BSD — status (proiect paralel, exercitiu pe hartie)</h2>" +
      "<p>Ultima rulare: " + esc(s.at || "niciodata inca") + "<br>Rezultat: " + esc(s.last || "-") + "</p>" +
      "<p>Cereri BSD azi: " + esc((st.counter && st.counter.used) || 0) + " (frana la " + BSD_DAY_BRAKE + ")</p>" +
      "<p>Arbitru MoviOdds: " + (env.MOVIODDS_API_KEY ? "activ" : "inactiv (fara secret MOVIODDS_API_KEY)") +
      " · cereri luna asta: " + esc((st.movi && st.movi.used) || 0) + " / " + MOVI_MONTH_BRAKE +
      " · verificate " + esc((st.movi && st.movi.verified) || 0) +
      " · respinse " + esc((st.movi && st.movi.rejected) || 0) +
      " · neverificate " + esc((st.movi && st.movi.unverified) || 0) + "</p>" +
      "<p>Jurnal: " + (st.log || []).length + " selectii notificate · decontate " + sum.n +
      " · castigate " + sum.wins + " · ROI flat " + sum.roi.toFixed(1) + "%</p>" +
      "<p>Calibrare: " + cal.n + " predictii decontate · factor " + calibrationFactor(cal).toFixed(2) +
      (cal.n ? " · Brier " + (cal.brier / cal.n).toFixed(3) : "") + "</p>" +
      ((st.errors || []).length ? "<p>Erori recente:<br>" + st.errors.map(esc).join("<br>") + "</p>" : "") +
      "<p>Fotbal live pe date BSD: xG live, momentum temperat (max ±7% pe lambda, inregistrat per alarma), " +
      "baza pre-meci din cote + forma + H2H, cote live BSD (snapshot 15 min, varsta cotei in mesaj).<br>" +
      "Alerta doar la cota ≥ 1,30 si sansa estimata ≥ 70% (cornere 73%), dezacord model-piata &gt;12pp respins, " +
      "cota mai veche de 16 min sau nemiscata dupa min 15 respinsa, " +
      "selectii deja decise excluse, fara handicap fotbal (DNB da), fara cutoff tarziu.<br>" +
      "Bilant la fiecare 10 alarme, bilant de sfarsit de zi 23:31, raport dimineata cu calibrare si Brier pe benzi de minut.</p>" +
      "Arbitru MoviOdds inainte de fiecare alarma: cota BSD mult peste bet365 (raport &gt;1,10 sau diferenta implicita &gt;8pp) = alarma respinsa; " +
      "potrivire nesigura sau piata lipsa = alarma marcata neverificata.<br>" +
      "<p>Test Telegram: adresa cu <b>/test</b>. Jurnal brut: <b>/log</b>. Respinse de arbitru: <b>/arbitru-log</b>.</p>" +
      "<p>Date: BSD Sports Data (sports.bzzoiro.com)</p></body></html>";
    return new Response(html, { headers: { "Content-Type": "text/html; charset=utf-8" } });
  },
};
export { runOnce, priorLambdas, liveLambdas, momentumValue, applyMomentum, calibrationFactor,
  minuteBand, parseBsdOdds, oddsAgeMin, footballCandidates, alreadyDecided, attachOdds,
  passesGates, pickPrincipal, mature, alertText, settleEntry, summarize, blockDue,
  blockReportText, dailyDue, dailyReportTexts, reportText, marketsFromLambdas, devig,
  timePlayed, MOMENTUM_MAX_EFFECT, BSD_DAY_BRAKE,
  normTeamTokens, teamSimilarity, matchMoviMatch, matchMoviDiag, moviQuoteFor, moviQuoteDiag, arbitruVerdict,
  moviBudgetState, fetchMoviBoard, arbitrate, MOVI_MONTH_BRAKE,
  dedupKeyFor, sentKvKey, sentMark, claimSent, releaseSent, sentForMatch, SENT_CACHE };
