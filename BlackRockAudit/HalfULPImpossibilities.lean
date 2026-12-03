import Mathlib.Tactic
import BlackRockAudit.Data

/-!
# Unconditional Half-ULP Impossibility Theorems (`¬ ∃`)

Every theorem in this module is universally quantified over **all** real unrounded values
consistent with BlackRock's printed display precision (`InHalfULP x printed step`).
No unrounded backing spreadsheet can rescue a contradiction proved here.

Summary of machine-checked impossibilities:
1. **HYPE Fig. 8 x Fig. 11 (same date: Oct. 31, 2026):**
   * `hype_staked_exceeds_circulating_irrefutable`: No unrounded `(price, circ, staked)` in the
     half-ULP box satisfies `staked / price ≤ circ`.
   * `hype_locked_tokens_must_be_staked`: For every realization in the box, staked HYPE exceeds
     `143.8%` of circulating float, forcing at least `132.5M` locked non-circulating tokens to be
     staked (`> 80.48%` of adjusted supply).
   * `hype_supply_conservation_irrefutable`: Under issuance-funded staking and burns bounded by
     gross TTM revenue (`B ≤ R`), net supply change is strictly positive (`≥ $79.25M`),
     contradicting net deflation (`≤ 0`, let alone `-1%`).
2. **Unfunded Staking Yields on 5 of 6 Staking Chains (Figs. 8 & 11):**
   * `eth_staking_unfunded_irrefutable`, `sol_staking_unfunded_irrefutable`,
     `trx_staking_unfunded_irrefutable`, `hype_staking_unfunded_irrefutable`,
     `avax_staking_unfunded_irrefutable`: Gross TTM revenue before all costs strictly falls short
     of implied annual staking payouts across the entire half-ULP box.
   * `trx_full_mc_zero_growth_irrefutable`: Applying TRX's `3.4%` yield to its `$29B` market cap
     yields net excess issuance `> +2.03%` of market cap even after 100% revenue burn, exceeding
     the `+0.5%` upper half-ULP edge of printed `0%` supply growth.
3. **Figure 9 vs. Figure 11 Revenue Bridge Fails on 6 of 7 Chains:**
   * `fig9_fig11_bridge_irrefutable_six_of_seven`: Annualized Fig. 9 `(TPS * avgFee * 365d)`
     cannot equal Fig. 11 TTM revenue for any unrounded values in the half-ULP box on ETH, SOL,
     BNB, TRX, HYPE, or XRP (`avax_fig9_fig11_overlaps` provides the honest control witness).
4. **Negative Net Protocol Earnings (Gross Revenue Minus Dilution) on All 4 Positive-Issuance Chains:**
   * `negative_net_protocol_earnings_irrefutable`: Across the entire half-ULP box, annual supply
     dilution strictly exceeds gross TTM revenue on ETH (`> 6.59x`), SOL (`> 6.90x` adj, `> 6.40x`
     circ), AVAX (`> 13.40x`), and XRP (`> 2,240x` adj, `> 1,419x` circ).
5. **Real After-Tax SOL Staking Yield Strictly Negative Even at 0% Validator Commission:**
   * `sol_real_after_tax_yield_negative_irrefutable`: At 40.8% U.S. tax on staking rewards, real
     after-tax SOL yield is strictly negative (`< -0.56%` at 0% commission; `< -0.86%` at 10%
     commission) across the entire Fig. 11 half-ULP box.
6. **BNB Corporate Auto-Burn Dominance (`> 99.1%`):**
   * `bnb_autoburn_dominance_irrefutable`: Organic `10%` gas-fee burn accounts for `< 0.33%` of
     the `(8%)` contraction using Fig. 11 revenue and `< 0.86%` even using Fig. 9 annualized fees.
7. **Page 17 Range Claim vs. Figure 11 XRP Multiple (`> 37x` Above ETH):**
   * `xrp_p17_range_claim_irrefutable`: Page 17 states Fig. 11 multiples top out at `~1,300x for
     ETH`, yet XRP's Fig. 11 adjusted multiple exceeds `49,792x` (`> 37x` ETH's maximum half-ULP
     multiple `< 1,337x`) across the entire half-ULP box.
8. **Hard-Cap FDV Multiples for HYPE (`1B` Cap) and AVAX (`720M` Cap):**
   * `fdv_hardcap_multiples_irrefutable`: Including excluded hard-cap allocations forces HYPE
     `> 116.9x` (`> 1.84x` the printed `63x` box ceiling) and AVAX `> 1,367x` (`> 1.45x` the
     printed `940x` box ceiling).
-/

namespace BlackRockAudit

section HypeJointImpossibilities

/-- **HYPE Fig. 8 x Fig. 11 Impossibility (Oct. 31, 2026 on both tables):**
No unrounded `(price, circSupplyM, stakedUSD_M)` consistent with half-ULP rounding of
`$88`, `302M`, and `$39B` can satisfy `stakedTokens ≤ circSupply`. -/
theorem hype_staked_exceeds_circulating_irrefutable :
    ¬ ∃ (p c S : ℝ),
      InHalfULP p 88 1 ∧
      InHalfULP c 302 1 ∧
      InHalfULP S 39000 1000 ∧
      S / p ≤ c := by
  rintro ⟨p, c, S, ⟨hp1, hp2⟩, ⟨hc1, hc2⟩, ⟨hS1, hS2⟩, hle⟩
  have hp : 0 < p := by linarith
  have hmul : S ≤ c * p := (div_le_iff₀ hp).mp hle
  nlinarith

/-- Quantitative sharpening of `hype_staked_exceeds_circulating_irrefutable`:
across the entire half-ULP box, implied staked HYPE strictly exceeds `143.8%` of circulating
supply, forces at least `132.5M` locked non-circulating tokens to be actively staked, and
exceeds `80.48%` of the entire `540M` adjusted supply. -/
theorem hype_locked_tokens_must_be_staked
    {p c a S : ℝ}
    (hp : InHalfULP p 88 1) (hc : InHalfULP c 302 1)
    (ha : InHalfULP a 540 1) (hS : InHalfULP S 39000 1000) :
    (1438 / 1000 : ℝ) * c < S / p ∧
    (1325 / 10 : ℝ) < S / p - c ∧
    (8048 / 10000 : ℝ) * a < S / p := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hc with ⟨hc1, hc2⟩
  rcases ha with ⟨ha1, ha2⟩
  rcases hS with ⟨hS1, hS2⟩
  have hpPos : 0 < p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpPos]; nlinarith
  · have h1 : (c + 1325 / 10) * p < S := by nlinarith
    have h2 : c + 1325 / 10 < S / p := (lt_div_iff₀ hpPos).mpr h1
    linarith
  · rw [lt_div_iff₀ hpPos]; nlinarith

/-- **HYPE Supply-Flow Conservation Impossibility:**
Across the entire half-ULP box for Fig. 8 staked value (`$39B`), Fig. 11 staking yield (`2.2%`),
and Fig. 11 gross TTM revenue (`$748M`, before all cost deductions), if staking rewards `y * S`
are funded by token issuance and token burns `B` cannot exceed gross TTM revenue (`B ≤ R`),
then net supply issuance is strictly positive (`≥ $79.25M`). No unrounded values can yield net
deflation (`≤ 0`, let alone `-1%`). -/
theorem hype_supply_conservation_irrefutable :
    ¬ ∃ (S y R B : ℝ),
      InHalfULP S 39000 1000 ∧
      InHalfULP y (22 / 1000) (1 / 1000) ∧
      InHalfULP R 748 1 ∧
      B ≤ R ∧
      y * S - B ≤ 0 := by
  rintro ⟨S, y, R, B, ⟨hS1, hS2⟩, ⟨hy1, hy2⟩, ⟨hR1, hR2⟩, hBR, hnet⟩
  nlinarith

theorem hype_supply_conservation_gap
    {S y R B : ℝ}
    (hS : InHalfULP S 39000 1000) (hy : InHalfULP y (22 / 1000) (1 / 1000))
    (hR : InHalfULP R 748 1) (hBR : B ≤ R) :
    (7925 / 100 : ℝ) ≤ y * S - B := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  nlinarith

end HypeJointImpossibilities

section UnfundedStakingYields

/-- **ETH:** Gross TTM revenue cannot fund printed staking payout across the entire half-ULP box
(`y * S - R ≥ $2,304.25M`, `y * S > 12.10 * R`). -/
theorem eth_staking_unfunded_irrefutable
    {S y R : ℝ}
    (hS : InHalfULP S 99000 1000) (hy : InHalfULP y (26 / 1000) (1 / 1000))
    (hR : InHalfULP R 207 1) :
    (230425 / 100 : ℝ) ≤ y * S - R ∧ (1210 / 100 : ℝ) * R < y * S := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  constructor <;> nlinarith

/-- **SOL:** Gross TTM revenue cannot fund printed staking payout across the entire half-ULP box
(`y * S - R ≥ $1,656.75M`, `y * S > 6.38 * R`). -/
theorem sol_staking_unfunded_irrefutable
    {S y R : ℝ}
    (hS : InHalfULP S 41000 1000) (hy : InHalfULP y (49 / 1000) (1 / 1000))
    (hR : InHalfULP R 307 1) :
    (165675 / 100 : ℝ) ≤ y * S - R ∧ (638 / 100 : ℝ) * R < y * S := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  constructor <;> nlinarith

/-- **TRX:** Even on Fig. 8's `$14B` staked subset, gross TTM revenue (`$355M`) strictly falls
short of the `3.4%` staking payout across the entire half-ULP box (`y * S - R ≥ $96.75M`,
`y * S > 1.27 * R`). Thus no unrounded realization permits fee-funded TRX staking yield. -/
theorem trx_staking_unfunded_irrefutable
    {S y R : ℝ}
    (hS : InHalfULP S 14000 1000) (hy : InHalfULP y (34 / 1000) (1 / 1000))
    (hR : InHalfULP R 355 1) :
    (9675 / 100 : ℝ) ≤ y * S - R ∧ (127 / 100 : ℝ) * R < y * S := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  constructor <;> nlinarith

/-- **TRX Full-MC Base vs. 0% Supply Growth:** If `3.4%` staking yield applies across the printed
`$29B` market cap base, excess payout over 100% of gross TTM revenue is `≥ $599.25M` and
strictly exceeds `+2.03%` of market cap, breaching the `+0.5%` half-ULP ceiling of `0%` growth. -/
theorem trx_full_mc_zero_growth_irrefutable
    {M y R : ℝ}
    (hM : InHalfULP M 29000 1000) (hy : InHalfULP y (34 / 1000) (1 / 1000))
    (hR : InHalfULP R 355 1) :
    (59925 / 100 : ℝ) ≤ y * M - R ∧ (203 / 10000 : ℝ) < (y * M - R) / M := by
  rcases hM with ⟨hM1, hM2⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  have hMpos : 0 < M := by linarith
  refine ⟨by nlinarith, ?_⟩
  rw [lt_div_iff₀ hMpos]
  nlinarith

/-- **HYPE:** Gross TTM revenue strictly falls short of `2.2% * $39B` across the entire half-ULP
box (`y * S - R ≥ $79.25M`, `y * S > 1.10 * R`). -/
theorem hype_staking_unfunded_irrefutable
    {S y R : ℝ}
    (hS : InHalfULP S 39000 1000) (hy : InHalfULP y (22 / 1000) (1 / 1000))
    (hR : InHalfULP R 748 1) :
    (7925 / 100 : ℝ) ≤ y * S - R ∧ (110 / 100 : ℝ) * R < y * S := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  constructor <;> nlinarith

/-- **AVAX:** Gross TTM revenue (`$4M`) strictly falls short of `5.4% * $2B` across the entire
half-ULP box (`y * S - R ≥ $75.75M`, `y * S > 17.83 * R`). -/
theorem avax_staking_unfunded_irrefutable
    {S y R : ℝ}
    (hS : InHalfULP S 2000 1000) (hy : InHalfULP y (54 / 1000) (1 / 1000))
    (hR : InHalfULP R 4 1) :
    (7575 / 100 : ℝ) ≤ y * S - R ∧ (1783 / 100 : ℝ) * R < y * S := by
  rcases hS with ⟨hS1, _⟩
  rcases hy with ⟨hy1, _⟩
  rcases hR with ⟨_, hR2⟩
  constructor <;> nlinarith

/-- Combined non-existence statement: on 5 of 6 staking chains (ETH, SOL, TRX, HYPE, AVAX),
no unrounded realization inside BlackRock's half-ULP boxes permits fee-funded staking (`y * S ≤ R`). -/
theorem staking_payout_exceeds_gross_rev_five_of_six :
    (¬ ∃ S y R : ℝ, InHalfULP S 99000 1000 ∧ InHalfULP y (26 / 1000) (1 / 1000) ∧ InHalfULP R 207 1 ∧ y * S ≤ R) ∧
    (¬ ∃ S y R : ℝ, InHalfULP S 41000 1000 ∧ InHalfULP y (49 / 1000) (1 / 1000) ∧ InHalfULP R 307 1 ∧ y * S ≤ R) ∧
    (¬ ∃ S y R : ℝ, InHalfULP S 14000 1000 ∧ InHalfULP y (34 / 1000) (1 / 1000) ∧ InHalfULP R 355 1 ∧ y * S ≤ R) ∧
    (¬ ∃ S y R : ℝ, InHalfULP S 39000 1000 ∧ InHalfULP y (22 / 1000) (1 / 1000) ∧ InHalfULP R 748 1 ∧ y * S ≤ R) ∧
    (¬ ∃ S y R : ℝ, InHalfULP S 2000 1000 ∧ InHalfULP y (54 / 1000) (1 / 1000) ∧ InHalfULP R 4 1 ∧ y * S ≤ R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨S, y, R, hS, hy, hR, hle⟩; linarith [(eth_staking_unfunded_irrefutable hS hy hR).1]
  · rintro ⟨S, y, R, hS, hy, hR, hle⟩; linarith [(sol_staking_unfunded_irrefutable hS hy hR).1]
  · rintro ⟨S, y, R, hS, hy, hR, hle⟩; linarith [(trx_staking_unfunded_irrefutable hS hy hR).1]
  · rintro ⟨S, y, R, hS, hy, hR, hle⟩; linarith [(hype_staking_unfunded_irrefutable hS hy hR).1]
  · rintro ⟨S, y, R, hS, hy, hR, hle⟩; linarith [(avax_staking_unfunded_irrefutable hS hy hR).1]

end UnfundedStakingYields

section Fig9Fig11RevenueBridge

/-- **Figure 9 vs. Figure 11 Revenue Bridge Impossibility (6 of 7 Chains):**
Across the entire half-ULP box, annualized Fig. 9 fee run-rate (`TPS * avgFee * 31.536`)
strictly misses Fig. 11 TTM revenue on ETH (`> 1.27x`), SOL (`< 0.47x`), BNB (`> 2.59x`),
TRX (`> 8.60x`), HYPE (`< 0.014x`), and XRP (`< 0.15x`). No unrounded values reconcile the
two tables on any of those six networks. -/
theorem fig9_fig11_bridge_irrefutable_six_of_seven :
    (∀ tps fee rev : ℝ, InHalfULP tps 21 1 → InHalfULP fee (4107 / 10000) (1 / 10000) →
      InHalfULP rev 207 1 → (127 / 100 : ℝ) * rev < tps * fee * secYrM) ∧
    (∀ tps fee rev : ℝ, InHalfULP tps 1790 1 → InHalfULP fee (25 / 10000) (1 / 10000) →
      InHalfULP rev 307 1 → tps * fee * secYrM < (47 / 100 : ℝ) * rev) ∧
    (∀ tps fee rev : ℝ, InHalfULP tps 119 1 → InHalfULP fee (1565 / 10000) (1 / 10000) →
      InHalfULP rev 225 1 → (259 / 100 : ℝ) * rev < tps * fee * secYrM) ∧
    (∀ tps fee rev : ℝ, InHalfULP tps 154 1 → InHalfULP fee (6320 / 10000) (1 / 10000) →
      InHalfULP rev 355 1 → (860 / 100 : ℝ) * rev < tps * fee * secYrM) ∧
    (∀ tps fee rev : ℝ, InHalfULP tps 5 1 → InHalfULP fee (569 / 10000) (1 / 10000) →
      InHalfULP rev 748 1 → tps * fee * secYrM < (14 / 1000 : ℝ) * rev) ∧
    (∀ tps fee rev : ℝ, InHalfULP tps 28 1 → InHalfULP fee (2 / 10000) (1 / 10000) →
      InHalfULP rev 2 1 → tps * fee * secYrM < (15 / 100 : ℝ) * rev) := by
  unfold secYrM InHalfULP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tps fee rev ⟨ht1, _⟩ ⟨hf1, _⟩ ⟨_, hr2⟩
    have hmul : (205 / 10 : ℝ) * (41065 / 100000 : ℝ) ≤ tps * fee := by nlinarith
    nlinarith
  · intro tps fee rev ⟨ht1, ht2⟩ ⟨hf1, hf2⟩ ⟨hr1, _⟩
    have hmul : tps * fee ≤ (17905 / 10 : ℝ) * (255 / 100000 : ℝ) := by nlinarith
    nlinarith
  · intro tps fee rev ⟨ht1, _⟩ ⟨hf1, _⟩ ⟨_, hr2⟩
    have hmul : (1185 / 10 : ℝ) * (15645 / 100000 : ℝ) ≤ tps * fee := by nlinarith
    nlinarith
  · intro tps fee rev ⟨ht1, _⟩ ⟨hf1, _⟩ ⟨_, hr2⟩
    have hmul : (1535 / 10 : ℝ) * (63195 / 100000 : ℝ) ≤ tps * fee := by nlinarith
    nlinarith
  · intro tps fee rev ⟨ht1, ht2⟩ ⟨hf1, hf2⟩ ⟨hr1, _⟩
    have hmul : tps * fee ≤ (55 / 10 : ℝ) * (5695 / 100000 : ℝ) := by nlinarith
    nlinarith
  · intro tps fee rev ⟨ht1, ht2⟩ ⟨hf1, hf2⟩ ⟨hr1, _⟩
    have hmul : tps * fee ≤ (285 / 10 : ℝ) * (25 / 100000 : ℝ) := by nlinarith
    nlinarith

/-- Honest control witness: AVAX is the sole chain where Fig. 9 annualized fees overlap
Fig. 11's half-ULP revenue box (`3 * 0.0415 * 31.536 = 3.926232 ∈ [3.5, 4.5]`). -/
theorem avax_fig9_fig11_overlaps :
    ∃ tps fee rev : ℝ,
      InHalfULP tps 3 1 ∧
      InHalfULP fee (415 / 10000) (1 / 10000) ∧
      InHalfULP rev 4 1 ∧
      tps * fee * secYrM = rev := by
  refine ⟨3, 415 / 10000, 3 * (415 / 10000) * secYrM, ?_, ?_, ?_, rfl⟩
  · unfold InHalfULP; norm_num
  · unfold InHalfULP; norm_num
  · unfold InHalfULP secYrM; norm_num

end Fig9Fig11RevenueBridge

section NegativeNetEarningsAndRealYield

/-- **Negative Net Protocol Earnings Across Entire Half-ULP Box (All 4 Positive-Issuance Chains):**
Annual USD dilution (`p * s * Δ`) strictly overwhelms gross TTM revenue (`R`) on ETH (`> 6.59x`,
net `< -$1,160M`), SOL (`> 6.90x` adj, `> 6.40x` circ, net `< -$1,816M`), AVAX (`> 13.40x`,
net `< -$55.8M`), and XRP (`> 2,240x` adj, `> 1,419x` circ, net `< -$5,599M`).
No unrounded realization yields non-negative protocol net earnings on any of these chains. -/
theorem negative_net_protocol_earnings_irrefutable :
    (∀ p s d R : ℝ, InHalfULP p 2252 1 → InHalfULP s 122 1 →
      InHalfULP d (1 / 100) (1 / 100) → InHalfULP R 207 1 →
      (659 / 100 : ℝ) * R < p * s * d ∧ R - p * s * d < -1160) ∧
    (∀ p s d R : ℝ, InHalfULP p 96 1 → InHalfULP s 636 1 →
      InHalfULP d (4 / 100) (1 / 100) → InHalfULP R 307 1 →
      (690 / 100 : ℝ) * R < p * s * d ∧ R - p * s * d < -1816) ∧
    (∀ p s d R : ℝ, InHalfULP p 96 1 → InHalfULP s 590 1 →
      InHalfULP d (4 / 100) (1 / 100) → InHalfULP R 307 1 →
      (640 / 100 : ℝ) * R < p * s * d ∧ R - p * s * d < -1662) ∧
    (∀ p s d R : ℝ, InHalfULP p (855 / 100) (1 / 100) → InHalfULP s 471 1 →
      InHalfULP d (2 / 100) (1 / 100) → InHalfULP R 4 1 →
      (1340 / 100 : ℝ) * R < p * s * d ∧ R - p * s * d < -(558 / 10)) ∧
    (∀ p s d R : ℝ, InHalfULP p (125 / 100) (1 / 100) → InHalfULP s 99986 1 →
      InHalfULP d (5 / 100) (1 / 100) → InHalfULP R 2 1 →
      (2240 : ℝ) * R < p * s * d ∧ R - p * s * d < -5599) ∧
    (∀ p s d R : ℝ, InHalfULP p (125 / 100) (1 / 100) → InHalfULP s 63351 1 →
      InHalfULP d (5 / 100) (1 / 100) → InHalfULP R 2 1 →
      (1419 : ℝ) * R < p * s * d ∧ R - p * s * d < -3546) := by
  unfold InHalfULP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (22515 / 10 : ℝ) * (1215 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (22515 / 10 : ℝ) * (1215 / 10 : ℝ) * (5 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (955 / 10 : ℝ) * (6355 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (955 / 10 : ℝ) * (6355 / 10 : ℝ) * (35 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (955 / 10 : ℝ) * (5895 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (955 / 10 : ℝ) * (5895 / 10 : ℝ) * (35 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (8545 / 1000 : ℝ) * (4705 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (8545 / 1000 : ℝ) * (4705 / 10 : ℝ) * (15 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (1245 / 1000 : ℝ) * (999855 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (1245 / 1000 : ℝ) * (999855 / 10 : ℝ) * (45 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith
  · intro p s d R ⟨hp1, _⟩ ⟨hs1, _⟩ ⟨hd1, _⟩ ⟨_, hR2⟩
    have hps : (1245 / 1000 : ℝ) * (633505 / 10 : ℝ) ≤ p * s := by nlinarith
    have hpsd : (1245 / 1000 : ℝ) * (633505 / 10 : ℝ) * (45 / 1000 : ℝ) ≤ p * s * d := by nlinarith
    constructor <;> linarith

/-- **Real After-Tax SOL Staking Yield Strictly Negative Even at 0% Validator Commission:**
At 40.8% top U.S. federal tax on staking rewards (leaving `0.592` after tax), across the entire
Fig. 11 half-ULP box (`4.9%` yield, `4%` supply growth):
* Even at **0% validator commission**, real after-tax yield is `< -0.56% < 0`.
* At **10% validator commission**, real after-tax yield is `< -0.86% < 0`. -/
theorem sol_real_after_tax_yield_negative_irrefutable
    {y d : ℝ}
    (hy : InHalfULP y (49 / 1000) (1 / 1000))
    (hd : InHalfULP d (4 / 100) (1 / 100)) :
    y * (592 / 1000 : ℝ) - d < -(56 / 10000 : ℝ) ∧
    y * (9 / 10 : ℝ) * (592 / 1000 : ℝ) - d < -(86 / 10000 : ℝ) := by
  rcases hy with ⟨_, hy2⟩
  rcases hd with ⟨hd1, _⟩
  constructor <;> linarith

/-- **BNB Corporate Auto-Burn Dominance (`> 99.1%` Across Entire Half-ULP Box):**
Fig. 9 states approx. `10%` of gas fees are burned on BNB Smart Chain, while Fig. 11 prints
`(8%)` YoY supply contraction (`δ ∈ [7.5%, 8.5%]`). Across the entire half-ULP box:
* `10%` of Fig. 11 gross TTM revenue is `< 0.33%` of the contraction (`> 99.67%` Auto-Burn).
* Even `10%` of the larger Fig. 9 annualized fee flow is `< 0.86%` of the contraction
  (`> 99.14%` Auto-Burn). -/
theorem bnb_autoburn_dominance_irrefutable
    {p s δ R tps fee : ℝ}
    (hp : InHalfULP p 704 1) (hs : InHalfULP s 132 1)
    (hδ : InHalfULP δ (8 / 100) (1 / 100)) (hR : InHalfULP R 225 1)
    (htps : InHalfULP tps 119 1) (hfee : InHalfULP fee (1565 / 10000) (1 / 10000)) :
    (1 / 10 : ℝ) * R < (33 / 10000 : ℝ) * (δ * p * s) ∧
    (1 / 10 : ℝ) * (tps * fee * secYrM) < (86 / 10000 : ℝ) * (δ * p * s) := by
  rcases hp with ⟨hp1, _⟩
  rcases hs with ⟨hs1, _⟩
  rcases hδ with ⟨hδ1, _⟩
  rcases hR with ⟨_, hR2⟩
  rcases htps with ⟨ht1, ht2⟩
  rcases hfee with ⟨hf1, hf2⟩
  have hps : (7035 / 10 : ℝ) * (1315 / 10 : ℝ) ≤ p * s := by nlinarith
  have hcon : (75 / 1000 : ℝ) * ((7035 / 10 : ℝ) * (1315 / 10 : ℝ)) ≤ δ * p * s := by nlinarith
  have htf : tps * fee ≤ (1195 / 10 : ℝ) * (15655 / 100000 : ℝ) := by nlinarith
  unfold secYrM
  constructor <;> linarith

end NegativeNetEarningsAndRealYield

section BuriedXrpAndHardCapFDV

/-- **Direct Prose-vs.-Table Contradiction (p. 17 vs. Fig. 11, p. 18):**
Page 17 states Figure 11 compares adjusted market cap with TTM revenue with calculated multiples
ranging "from ~60x for HYPE to ~1,300x for ETH", omitting XRP as "N/M". Across the entire
half-ULP box:
1. XRP's adjusted multiple strictly exceeds `49,792x` (circulating alone exceeds `31,548x`).
2. ETH's maximum possible Fig. 11 multiple is strictly `< 1,337x`.
3. Therefore XRP's multiple strictly exceeds `37x` ETH's maximum possible multiple (`¬ ∃`
   realization where ETH tops the Figure 11 table). -/
theorem xrp_p17_range_claim_irrefutable
    {pX adjX circX revX pE adjE revE : ℝ}
    (hpX : InHalfULP pX (125 / 100) (1 / 100))
    (hadjX : InHalfULP adjX 99986 1)
    (hcircX : InHalfULP circX 63351 1)
    (hrevX : InHalfULP revX 2 1)
    (hpE : InHalfULP pE 2252 1)
    (hadjE : InHalfULP adjE 122 1)
    (hrevE : InHalfULP revE 207 1) :
    (49792 : ℝ) < (pX * adjX) / revX ∧
    (31548 : ℝ) < (pX * circX) / revX ∧
    (pE * adjE) / revE < (1337 : ℝ) ∧
    (37 : ℝ) * ((pE * adjE) / revE) < (pX * adjX) / revX := by
  rcases hpX with ⟨hpX1, _⟩
  rcases hadjX with ⟨hadjX1, _⟩
  rcases hcircX with ⟨hcircX1, _⟩
  rcases hrevX with ⟨hrevX1, hrevX2⟩
  rcases hpE with ⟨hpE1, hpE2⟩
  rcases hadjE with ⟨hadjE1, hadjE2⟩
  rcases hrevE with ⟨hrevE1, _⟩
  have hrXpos : 0 < revX := by linarith
  have hrEpos : 0 < revE := by linarith
  have h1 : (49792 : ℝ) < (pX * adjX) / revX := by
    rw [lt_div_iff₀ hrXpos]
    have hmul : (1245 / 1000 : ℝ) * (999855 / 10 : ℝ) ≤ pX * adjX := by nlinarith
    linarith
  have h2 : (31548 : ℝ) < (pX * circX) / revX := by
    rw [lt_div_iff₀ hrXpos]
    have hmul : (1245 / 1000 : ℝ) * (633505 / 10 : ℝ) ≤ pX * circX := by nlinarith
    linarith
  have h3 : (pE * adjE) / revE < (1337 : ℝ) := by
    rw [div_lt_iff₀ hrEpos]
    have hmul : pE * adjE ≤ (22525 / 10 : ℝ) * (1225 / 10 : ℝ) := by nlinarith
    linarith
  exact ⟨h1, h2, h3, by linarith⟩

/-- **Excluded Hard-Cap FDV Multiples (HYPE `1,000M` Cap and AVAX `720M` Cap):**
BlackRock's "Adjusted Supply" excludes `≥ 459.5M` HYPE (`> 45.9%` of its 1B cap) and `≥ 248.5M`
AVAX (`> 34.5%` of its 720M cap). Across the entire half-ULP box, full hard-cap FDV/Revenue
strictly exceeds `116.9x` on HYPE (`> 1.84x` the `63.5x` upper bound of BlackRock's printed
`63x` cell) and `1,367x` on AVAX (`> 1.45x` the `940.5x` upper bound of BlackRock's printed
`940x` cell). -/
theorem fdv_hardcap_multiples_irrefutable
    {pH adjH revH pA adjA revA : ℝ}
    (hpH : InHalfULP pH 88 1) (hadjH : InHalfULP adjH 540 1) (hrevH : InHalfULP revH 748 1)
    (hpA : InHalfULP pA (855 / 100) (1 / 100)) (hadjA : InHalfULP adjA 471 1)
    (hrevA : InHalfULP revA 4 1) :
    (4595 / 10 : ℝ) ≤ 1000 - adjH ∧
    (1169 / 10 : ℝ) < (pH * 1000) / revH ∧
    (2485 / 10 : ℝ) ≤ 720 - adjA ∧
    (1367 : ℝ) < (pA * 720) / revA := by
  rcases hpH with ⟨hpH1, _⟩
  rcases hadjH with ⟨_, hadjH2⟩
  rcases hrevH with ⟨hrevH1, hrevH2⟩
  rcases hpA with ⟨hpA1, _⟩
  rcases hadjA with ⟨_, hadjA2⟩
  rcases hrevA with ⟨hrevA1, hrevA2⟩
  have hrHpos : 0 < revH := by linarith
  have hrApos : 0 < revA := by linarith
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · rw [lt_div_iff₀ hrHpos]; nlinarith
  · rw [lt_div_iff₀ hrApos]; nlinarith

end BuriedXrpAndHardCapFDV

end BlackRockAudit
