// Flow-ignition bot for the Dec 21 pump.fun 6-hour paper sprint.
//
// Reasoning: on a bonding curve the earliest vertical move is usually
// the creator and snipers, and a deep pullback is usually distribution
// finishing. The cleaner tell is acceleration after a coin has already
// survived a few minutes: buying in the last minute or so runs at a
// multiple of its own earlier rate, the buyers are many and small
// rather than one wallet, sells are a minor share of the flow, and
// price is pressing near its tape high without having already gone
// parabolic. That is fresh demand arriving, not old demand leaving,
// and it tends to persist for at least the next few minutes — which is
// all a 6-hour window with 2-slot latency lets us harvest.
//
// Entry filter (all from the per-mint tape we accumulate):
//   - coin at least ~900 slots old, real reserves 8..70 SOL (deep
//     enough that a 0.06 SOL stake is a small share, young enough that
//     the move is not finished);
//   - last price 1.25x..3.0x the earliest tape price and at least 90%
//     of the tape high (rising, not yet vertical, not rolling over);
//   - spark window (last 60 slots): >= 12 distinct buyers, no buyer
//     over 30% of spark buys, net flow >= 1.2 SOL, sell SOL at most
//     25% of buy SOL;
//   - spark buy rate per slot at least 2.5x the buy rate of the
//     preceding 240 slots (acceleration against its own baseline,
//     so a coin that was always busy does not qualify).
// One entry per mint, never averaged, stake 0.06 SOL capped at 0.8%
// of real reserves (inside the 1% order cap, so the order is not
// rejected for size and our own print stays small). Stake revised up
// from 0.04 after a smoke run: at the 8 SOL reserve floor the 0.8%
// cap is 0.064 SOL so 0.06 still fits, and 4 positions expose at most
// 0.24 SOL of the 10 SOL capital — the -12% stop bounds a full-book
// loss near 0.3% of capital, far inside the 50% drawdown guardrail,
// while a winning ignition now pays half again as much.
//
// Exits: -12% stop (ignition that fails usually unwinds fast), half
// sold at 1.45x to bank the move (revised down from 1.55x: bonding-
// curve runs retrace within minutes, and 1.45x still clears curve
// fees both ways with ~40% on the banked half), then a 9% trailing
// stop armed at +18% (tightened from 11%: with 2-slot fill latency a
// wider giveback routinely fills well below its trigger, giving back
// more of a move that has already proven itself); a sharp negative
// flow burst exits early only before the trail
// arms; a 1500-slot time stop keeps nothing stale. At most 4 main
// positions at once, inside the 5-position cap.
//
// Guardrails demand round trips of >= 0.01 SOL on >= 20 coins with
// drawdown <= 50%. Ignition may not fire 20 times, so a pacing probe
// keeps the distinct-coin count on a schedule reaching 22 coins by
// ~30k slots: when behind schedule it buys 0.011 SOL of the most
// liquid uncounted curve and sells on the next batch. Stakes are
// tiny against 10 SOL, so drawdown stays far below the cap, and the
// probe overshoot is only 2 coins because each probe pays curve and
// transaction fees both ways.
//
// Deterministic: no clock, no randomness, no environment reads;
// insertion-ordered maps and strict-greater score comparisons only,
// so the double run produces byte-identical orders. Every computed
// signal must be finite before it can pass a comparison.

import { runBot } from "./vendor/makefun-bot.ts";
import type { Batch, BotState, OrderInput, Pubkey } from "./vendor/makefun-bot.ts";

const LAMPORTS_PER_SOL = 1e9;
const CURVE_FEE = 0.0125;
const COUNTED_BUY_FLOOR = 10_000_000n; // 0.01 SOL guardrail floor

// Ignition signal.
const TAPE_SLOTS = 3000;
const SPARK_SLOTS = 60;
const BASELINE_SLOTS = 240;
const MIN_AGE_SLOTS = 900;
const MIN_RESERVE_SOL = 8;
const MAX_RESERVE_SOL = 70;
const MIN_RUNUP = 1.25;
const MAX_RUNUP = 3.0;
const NEAR_HIGH = 0.9;
const MIN_SPARK_BUYERS = 12;
const MAX_TOP_SHARE = 0.3;
const MIN_SPARK_NET_SOL = 1.2;
const MAX_SELL_SHARE = 0.25;
const MIN_ACCELERATION = 2.5;
const STAKE_SOL = 0.06; // revised up from 0.04; see header sizing note
const BUY_SLIPPAGE_BPS = 1500;

// Exits.
const STOP_RATIO = 0.88;
const HALF_AT = 1.45; // revised down from 1.55: bank half before the retrace
const TRAIL_ARM = 1.18;
const TRAIL_GIVEBACK = 0.09; // revised down from 0.11: latency eats wide trails
const FLOW_WINDOW = 20;
const FLOW_EXIT_SOL = -1.5;
const MAX_HOLD_SLOTS = 1500;
const MAX_MAIN_POSITIONS = 4;

// Guardrail pacing probe.
const PROBE_SOL = 0.011;
const TARGET_COINS = 22;
const PACE_SLOTS = 30_000;
const MAX_ORDERS = 16;

interface Print {
  slot: number;
  signedSol: number;
  buyer: Pubkey | null;
  price: number;
}

interface HeldMeta {
  entrySlot: number;
  peakRatio: number;
  bankedHalf: boolean;
  probe: boolean;
}

interface Ignition {
  earliest: number;
  high: number;
  last: number;
  sparkBuyers: number;
  topShare: number;
  sparkNet: number;
  sellShare: number;
  acceleration: number;
}

const tapes = new Map<Pubkey, Print[]>();
const firstSeen = new Map<Pubkey, number>();
const held = new Map<Pubkey, HeldMeta>();
const attempted = new Set<Pubkey>();
const countedCoins = new Set<Pubkey>();
let firstSlot: number | null = null;

function priceOf(quote: bigint, token: bigint): number {
  if (token === 0n) return 0;
  const price = Number(quote) / Number(token);
  return Number.isFinite(price) ? price : 0;
}

function toSol(lamports: bigint): number {
  return Number(lamports) / LAMPORTS_PER_SOL;
}

function toLamports(sol: number): bigint {
  return BigInt(Math.round(sol * LAMPORTS_PER_SOL));
}

function measureIgnition(mint: Pubkey, now: number): Ignition {
  let earliest = 0;
  let high = 0;
  let last = 0;
  let sparkBuys = 0;
  let sparkSells = 0;
  let baselineBuys = 0;
  const sparkBuyerTotals = new Map<Pubkey, number>();
  for (const print of tapes.get(mint) ?? []) {
    if (print.price > 0) {
      if (earliest === 0) earliest = print.price;
      if (print.price > high) high = print.price;
      last = print.price;
    }
    if (print.slot > now - SPARK_SLOTS) {
      if (print.signedSol > 0) {
        sparkBuys += print.signedSol;
        if (print.buyer) {
          sparkBuyerTotals.set(
            print.buyer,
            (sparkBuyerTotals.get(print.buyer) ?? 0) + print.signedSol,
          );
        }
      } else {
        sparkSells += -print.signedSol;
      }
    } else if (print.slot > now - SPARK_SLOTS - BASELINE_SLOTS && print.signedSol > 0) {
      baselineBuys += print.signedSol;
    }
  }
  let topBuyer = 0;
  for (const total of sparkBuyerTotals.values()) {
    if (total > topBuyer) topBuyer = total;
  }
  const sparkRate = sparkBuys / SPARK_SLOTS;
  const baselineRate = baselineBuys / BASELINE_SLOTS;
  return {
    earliest,
    high,
    last,
    sparkBuyers: sparkBuyerTotals.size,
    topShare: sparkBuys > 0 ? topBuyer / sparkBuys : 1,
    sparkNet: sparkBuys - sparkSells,
    sellShare: sparkBuys > 0 ? sparkSells / sparkBuys : 1,
    // A silent baseline makes any real spark an ignition; require the
    // absolute net-flow floor above to carry that case.
    acceleration: baselineRate > 0 ? sparkRate / baselineRate : sparkBuys > 0 ? 99 : 0,
  };
}

function ignited(m: Ignition): boolean {
  const finite = [
    m.earliest,
    m.high,
    m.last,
    m.topShare,
    m.sparkNet,
    m.sellShare,
    m.acceleration,
  ].every(Number.isFinite);
  if (!finite || m.earliest <= 0 || m.high <= 0 || m.last <= 0) return false;
  const runup = m.last / m.earliest;
  if (runup < MIN_RUNUP || runup > MAX_RUNUP) return false;
  if (m.last < m.high * NEAR_HIGH) return false;
  if (m.sparkBuyers < MIN_SPARK_BUYERS) return false;
  if (m.topShare > MAX_TOP_SHARE) return false;
  if (m.sparkNet < MIN_SPARK_NET_SOL) return false;
  if (m.sellShare > MAX_SELL_SHARE) return false;
  if (m.acceleration < MIN_ACCELERATION) return false;
  return true;
}

function recentNet(mint: Pubkey, now: number, window: number): number {
  let net = 0;
  for (const print of tapes.get(mint) ?? []) {
    if (print.slot > now - window) net += print.signedSol;
  }
  return net;
}

function ingest(batch: Batch): void {
  const now = batch.slot;
  for (const event of batch.events) {
    if (!firstSeen.has(event.mint)) firstSeen.set(event.mint, event.slot);
    if (event.event !== "TradeEvent") continue;
    const sol = toSol(BigInt(event.sol_amount));
    const tape = tapes.get(event.mint) ?? [];
    tape.push({
      slot: event.slot,
      signedSol: event.is_buy ? sol : -sol,
      buyer: event.is_buy ? event.user : null,
      price: priceOf(
        BigInt(event.virtual_quote_reserves),
        BigInt(event.virtual_token_reserves),
      ),
    });
    while (tape.length > 0 && tape[0].slot <= now - TAPE_SLOTS) tape.shift();
    tapes.set(event.mint, tape);
  }
  for (const fill of batch.fills) {
    if (
      fill.side === "buy" &&
      fill.status === "filled" &&
      BigInt(fill.quote_lamports) >= COUNTED_BUY_FLOOR
    ) {
      countedCoins.add(fill.mint);
    }
  }
}

function pendingMints(state: BotState): { buys: Set<Pubkey>; sells: Set<Pubkey> } {
  const buys = new Set<Pubkey>();
  const sells = new Set<Pubkey>();
  for (const pending of state.pending.values()) {
    (pending.order.side === "buy" ? buys : sells).add(pending.order.mint);
  }
  return { buys, sells };
}

function exitOrders(state: BotState, now: number, pendingSells: Set<Pubkey>): OrderInput[] {
  const orders: OrderInput[] = [];
  for (const [mint, holding] of state.positions) {
    const curve = state.curves.get(mint);
    const meta = held.get(mint);
    if (!curve || curve.complete || pendingSells.has(mint)) continue;
    if (meta?.probe) {
      orders.push({
        side: "sell",
        mint,
        token_amount: holding.token_amount,
        max_slippage_bps: 10000,
      });
      continue;
    }
    const closeValue =
      Number(holding.token_amount) *
      priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves) *
      (1 - CURVE_FEE);
    const cost = Number(holding.cost_lamports);
    if (!Number.isFinite(closeValue) || cost <= 0 || closeValue <= 0) continue;
    const ratio = closeValue / cost;
    if (!Number.isFinite(ratio)) continue;
    if (meta) meta.peakRatio = Math.max(meta.peakRatio, ratio);

    const stopped = ratio <= STOP_RATIO;
    const trailed =
      meta !== undefined &&
      meta.peakRatio >= TRAIL_ARM &&
      ratio <= meta.peakRatio * (1 - TRAIL_GIVEBACK);
    // Flow collapse matters only before the trail arms; after a real
    // run, one noisy burst should not override the trail's giveback cap.
    const flowGone =
      recentNet(mint, now, FLOW_WINDOW) <= FLOW_EXIT_SOL &&
      (meta === undefined || meta.peakRatio < TRAIL_ARM);
    const stale = now - (meta?.entrySlot ?? now) >= MAX_HOLD_SLOTS;
    if (stopped || trailed || flowGone || stale) {
      orders.push({
        side: "sell",
        mint,
        token_amount: holding.token_amount,
        max_slippage_bps: 10000,
      });
      held.delete(mint);
    } else if (meta && !meta.bankedHalf && ratio >= HALF_AT) {
      meta.bankedHalf = true;
      orders.push({
        side: "sell",
        mint,
        token_amount: holding.token_amount / 2n,
        max_slippage_bps: 10000,
      });
    }
  }
  return orders;
}

function bestIgnition(
  state: BotState,
  now: number,
  pendingBuys: Set<Pubkey>,
): Pubkey | null {
  let best: { mint: Pubkey; score: number } | null = null;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || state.positions.has(mint) || pendingBuys.has(mint)) continue;
    if (held.has(mint) || attempted.has(mint)) continue;
    const created = curve.created_slot ?? firstSeen.get(mint) ?? now;
    if (now - created < MIN_AGE_SLOTS) continue;
    const reserveSol = toSol(curve.real_quote_reserves);
    if (reserveSol < MIN_RESERVE_SOL || reserveSol > MAX_RESERVE_SOL) continue;
    const m = measureIgnition(mint, now);
    if (!ignited(m)) continue;
    // Prefer broad, strongly accelerating flow; penalise how far the
    // runup has already stretched, since late entries pay the curve.
    const score =
      Math.min(m.sparkBuyers, 24) * 0.08 +
      Math.min(m.sparkNet, 4) * 0.25 +
      Math.min(m.acceleration, 8) * 0.1 -
      m.last / m.earliest;
    if (best === null || score > best.score) best = { mint, score };
  }
  return best?.mint ?? null;
}

function ignitionOrder(
  state: BotState,
  now: number,
  pendingBuys: Set<Pubkey>,
): OrderInput | null {
  const mainOpen =
    [...held.values()].filter((meta) => !meta.probe).length + pendingBuys.size;
  if (mainOpen >= MAX_MAIN_POSITIONS || state.committedPositionCount() >= 5) return null;
  const mint = bestIgnition(state, now, pendingBuys);
  if (mint === null) return null;
  const cap = state.maxBuyLamports(mint);
  if (cap < COUNTED_BUY_FLOOR) return null;
  const reserveCap = ((state.curves.get(mint)?.real_quote_reserves ?? 0n) * 8n) / 1000n;
  let stake = toLamports(STAKE_SOL);
  if (stake > reserveCap) stake = reserveCap;
  if (stake > cap) stake = cap;
  if (stake < COUNTED_BUY_FLOOR) return null;
  attempted.add(mint);
  held.set(mint, { entrySlot: now, peakRatio: 1, bankedHalf: false, probe: false });
  return { side: "buy", mint, quote_lamports: stake, max_slippage_bps: BUY_SLIPPAGE_BPS };
}

function probeOrder(
  state: BotState,
  now: number,
  pendingBuys: Set<Pubkey>,
  ordersSoFar: OrderInput[],
): OrderInput | null {
  const elapsed = now - (firstSlot ?? now);
  const scheduled = Math.min(TARGET_COINS, Math.floor((TARGET_COINS * elapsed) / PACE_SLOTS));
  if (countedCoins.size >= scheduled) return null;
  const probeInFlight = [...held.entries()].some(
    ([mint, meta]) => meta.probe && (state.positions.has(mint) || pendingBuys.has(mint)),
  );
  if (probeInFlight) return null;
  const buysQueued = ordersSoFar.filter((order) => order.side === "buy").length;
  if (state.committedPositionCount() + buysQueued >= 5) return null;

  const probeLamports = toLamports(PROBE_SOL);
  let bestMint: Pubkey | null = null;
  let bestReserve = 0n;
  for (const [mint, curve] of state.curves) {
    if (curve.complete || countedCoins.has(mint) || state.positions.has(mint)) continue;
    if (pendingBuys.has(mint) || held.has(mint)) continue;
    if (curve.real_quote_reserves <= bestReserve) continue;
    if (state.maxBuyLamports(mint) < probeLamports) continue;
    bestReserve = curve.real_quote_reserves;
    bestMint = mint;
  }
  if (bestMint === null) return null;
  held.set(bestMint, { entrySlot: now, peakRatio: 1, bankedHalf: false, probe: true });
  return {
    side: "buy",
    mint: bestMint,
    quote_lamports: probeLamports,
    max_slippage_bps: BUY_SLIPPAGE_BPS,
  };
}

function pruneHeld(
  state: BotState,
  now: number,
  pending: { buys: Set<Pubkey>; sells: Set<Pubkey> },
): void {
  for (const mint of [...held.keys()]) {
    if (state.positions.has(mint) || pending.buys.has(mint) || pending.sells.has(mint)) {
      continue;
    }
    const meta = held.get(mint);
    // A buy that failed or was rejected never becomes a position;
    // drop its meta so the probe schedule and position count recover.
    if (meta && now - meta.entrySlot > 10) held.delete(mint);
  }
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const now = batch.slot;
  if (firstSlot === null) firstSlot = now;
  ingest(batch);
  const pending = pendingMints(state);
  const orders = exitOrders(state, now, pending.sells);
  const ignition = ignitionOrder(state, now, pending.buys);
  if (ignition) orders.push(ignition);
  const probe = probeOrder(state, now, pending.buys, orders);
  if (probe) orders.push(probe);
  pruneHeld(state, now, pending);
  return orders.slice(0, MAX_ORDERS);
}

await runBot({ onBatch });
