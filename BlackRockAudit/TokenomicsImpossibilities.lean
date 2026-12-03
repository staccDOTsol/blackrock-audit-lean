import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Formal Tokenomics Impossibilities Against BlackRock's Core Value-Accrual Thesis

Self-contained Lean 4 + Mathlib formal proofs (zero external package dependencies; extending
the framework in `staccDOTsol/cascades-lean`) refuting four structural leaps in BlackRock's
*Smart Contract Blockchains* (pp. 7, 10, 16-19):

1. **Closed-System Conservation & Burn Neutrality:**
   * `closed_system_zero_sum` and `no_strictly_positive_closed_system`: In any closed
     resource-conserving flow (`∑ i, ΔR i = 0`), every coalition's net gain is the exact net
     outflow of the complement; no mechanism can make every participant strictly better off.
   * `burn_conserves_total_backing`: Burning `B` tokens out of supply `S₀` backed by total value
     `R₀` leaves total value `(S₀ - B) * (R₀ / (S₀ - B)) = R₀` invariant. Burning redistributes
     claims across remaining holders; it creates zero net external wealth.
   * `net_deflation_iff_burn_gt_issuance`: Supply contracts strictly iff burns exceed issuance,
     and fee-funded deflation requires `β * F > I`.

2. **Sovereign-Scale TradFi Migration Saturation (`$319T` Baseline, pp. 10, 18-19):**
   * `effectiveDepth`, `finiteExtArbProfit_le_opt`, `effectiveDepth_lt_both`: Cross-venue
     arbitrage volume between an on-chain pool of depth `D` and an external TradFi market of
     depth `D_ext` is governed by harmonic effective depth `D_eff = D * D_ext / (D + D_ext)`.
   * `sovereign_share_effectiveDepth` and `sovereign_share_max_at_half`: Splitting total global
     market depth `W > 0` (instantiated explicitly at BlackRock's `$319T` baseline) into on-chain
     share `s * W` and external TradFi share `(1 - s) * W` gives `D_eff = s * (1 - s) * W`,
     uniquely maximized at `s = 1/2` (`W / 4`).
   * `sovereign_migration_strictly_degrades_past_half`: For ANY `1/2 ≤ s₁ < s₂ ≤ 1`, moving
     further toward full TradFi migration strictly **reduces** both absolute cross-venue turnover
     and per-unit fee/burn yield (`1 - s → 0`), hitting `0` at full migration (`s = 1`).
   * `saturated_yield_tendsto_zero`: Against any fixed finite external market `D_ext > 0`,
     per-unit yield `c * D_eff(κ * L, D_ext) / L → 0` as on-chain depth `L → ∞`.

3. **Omitted CLMM LVR & Regime-Invariant Break-Even (pp. 16-19):**
   * `clmm_inRange_exact_lvr`: Exact closed-form in-range concentrated-liquidity arbitrage loss
     `L_v3 * (s_ext - s_0)^2 / s_0`, strictly positive for every nonzero price move `s_ext ≠ s_0`.
   * `burnOnly_permanent_shock_neg`: When fee/burn capture scales linearly (`α * f * D * |ε|`)
     while LVR scales quadratically (`(D / 2) * ε^2`), every permanent shock `|ε| > 2 * α * f`
     produces strictly negative net P&L.
   * `multiperiod_lvr_regime_invariant`: Over ANY finite horizon `T ≥ 1`, multiperiod net P&L is
     strictly positive iff `ε < 2 * c_rev / m^2`, completely invariant to `T`. Time never cures
     an adverse-selection-dominated fee regime.

4. **Fee-Compression Revenue Paradox (pp. 16, 18, 19):**
   * `fee_compression_reduces_revenue`: Cutting per-transaction fee by factor `k ∈ (0, 1)` while
     multiplying paid volume by `g > 0` strictly **reduces** gross protocol revenue whenever
     `g * k < 1` (e.g., a 100x fee cut via L2 blobs requires `> 100x` sustained paid volume just
     to avoid revenue collapse).
-/

namespace BlackRockAudit

section ClosedSystemConservation

/-- **Closed-System Zero-Sum Conservation Law:**
In any finite population `ι` with conserved total reserves (`∑ i, ΔR i = 0`), any coalition `S`'s
net gain equals the exact net outflow of the complement `Sᶜ`. -/
theorem closed_system_zero_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ΔR : ι → ℝ) (hcons : ∑ i : ι, ΔR i = 0) (S : Finset ι) :
    ∑ i ∈ S, ΔR i = -(∑ i ∈ Sᶜ, ΔR i) := by
  have hpart : (∑ i ∈ S, ΔR i) + (∑ i ∈ Sᶜ, ΔR i) = ∑ i : ι, ΔR i :=
    Finset.sum_add_sum_compl S ΔR
  linarith

/-- No closed resource-conserving transfer or burn mechanism can give every participant strictly
positive net reserves simultaneously (`¬ ∀ i, 0 < ΔR i`). -/
theorem no_strictly_positive_closed_system {ι : Type*} [Fintype ι] [Nonempty ι]
    (ΔR : ι → ℝ) (hcons : ∑ i : ι, ΔR i = 0) :
    ¬ (∀ i : ι, 0 < ΔR i) := by
  intro hall
  have hpos : 0 < ∑ i : ι, ΔR i :=
    Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
  linarith

/-- Per-token claim on backing `R₀` after burning `B` tokens from supply `S₀`. -/
noncomputable def postBurnNAV (R₀ S₀ B : ℝ) : ℝ :=
  R₀ / (S₀ - B)

/-- **Burn Neutrality / Aggregate Backing Conservation:**
Burning `B` tokens from supply `S₀` (`B ≠ S₀`) raises per-token claim `R₀ / (S₀ - B)` solely by
shrinking the denominator while keeping total aggregate backing `(S₀ - B) * postBurnNAV = R₀`
identically unchanged. -/
theorem burn_conserves_total_backing {R₀ S₀ B : ℝ} (hS : S₀ - B ≠ 0) :
    (S₀ - B) * postBurnNAV R₀ S₀ B = R₀ := by
  unfold postBurnNAV
  field_simp [hS]

/-- Net supply declines strictly if and only if burns strictly exceed new issuance;
if burns are funded by share `β` of gross fees `F`, net deflation requires `I < β * F`. -/
theorem net_deflation_iff_burn_gt_issuance (I B β F : ℝ) (hB : B = β * F) :
    (I - B < 0 ↔ I < B) ∧ (I - B < 0 ↔ I < β * F) := by
  subst hB
  constructor <;> constructor <;> intro h <;> linarith

end ClosedSystemConservation

section SovereignMigrationSaturation

/-- Harmonic effective depth between an internal on-chain pool of depth `D` and an external
TradFi reference market of finite depth `D_ext`. -/
noncomputable def effectiveDepth (D D_ext : ℝ) : ℝ :=
  D * D_ext / (D + D_ext)

/-- Cross-venue arbitrage profit for trade size `q` on initial price gap `r` against finite
internal depth `D` and external depth `D_ext`. -/
noncomputable def finiteExtArbProfit (D D_ext r q : ℝ) : ℝ :=
  r * q - (1 / (2 * D) + 1 / (2 * D_ext)) * q ^ 2

/-- Optimal cross-venue arbitrage size is `q* = effectiveDepth D D_ext * r`. -/
theorem finiteExtArbProfit_le_opt {D D_ext : ℝ} (hD : 0 < D) (hExt : 0 < D_ext) (r q : ℝ) :
    finiteExtArbProfit D D_ext r q ≤
      finiteExtArbProfit D D_ext r (effectiveDepth D D_ext * r) := by
  have hsum : 0 < D + D_ext := by linarith
  have hcoeff : 1 / (2 * D) + 1 / (2 * D_ext) = 1 / (2 * effectiveDepth D D_ext) := by
    unfold effectiveDepth
    field_simp [hD.ne', hExt.ne', hsum.ne']
    ring
  have heff : 0 < effectiveDepth D D_ext := by unfold effectiveDepth; positivity
  unfold finiteExtArbProfit
  rw [hcoeff]
  have hsq :
      (r * (effectiveDepth D D_ext * r) -
        1 / (2 * effectiveDepth D D_ext) * (effectiveDepth D D_ext * r) ^ 2) -
      (r * q - 1 / (2 * effectiveDepth D D_ext) * q ^ 2) =
      (q - effectiveDepth D D_ext * r) ^ 2 / (2 * effectiveDepth D D_ext) := by
    field_simp [heff.ne']
    ring
  have hnn : 0 ≤ (q - effectiveDepth D D_ext * r) ^ 2 / (2 * effectiveDepth D D_ext) := by
    positivity
  linarith

/-- Harmonic effective depth is strictly smaller than BOTH internal depth `D` and external
depth `D_ext`. -/
theorem effectiveDepth_lt_both {D D_ext : ℝ} (hD : 0 < D) (hExt : 0 < D_ext) :
    effectiveDepth D D_ext < D ∧ effectiveDepth D D_ext < D_ext := by
  unfold effectiveDepth
  have hsum : 0 < D + D_ext := by linarith
  constructor
  · rw [div_lt_iff₀ hsum]; nlinarith
  · rw [div_lt_iff₀ hsum]; nlinarith

/-- Splitting total global market depth `W ≠ 0` into on-chain share `s * W` and external TradFi
share `(1 - s) * W` yields exact harmonic depth `s * (1 - s) * W` and per-unit yield retention
`1 - s`. -/
theorem sovereign_share_effectiveDepth {W s : ℝ} (hW : W ≠ 0) (hs : s ≠ 0) :
    effectiveDepth (s * W) ((1 - s) * W) = s * (1 - s) * W ∧
    effectiveDepth (s * W) ((1 - s) * W) / (s * W) = 1 - s := by
  unfold effectiveDepth
  have hsum : s * W + (1 - s) * W = W := by ring
  rw [hsum]
  constructor
  · field_simp [hW]
  · field_simp [hW, hs]

/-- **Unique Maximum at 50% Migration (`s = 1/2`):**
For any positive global wealth `W > 0`, cross-venue harmonic depth `s * (1 - s) * W` achieves its
unique global maximum `W / 4` at `s = 1/2`. -/
theorem sovereign_share_max_at_half {W : ℝ} (hW : 0 < W) (s : ℝ) :
    s * (1 - s) * W ≤ W / 4 ∧
    (s * (1 - s) * W = W / 4 ↔ s = 1 / 2) := by
  have hsq : s * (1 - s) * W = W / 4 - W * (s - 1 / 2) ^ 2 := by ring
  rw [hsq]
  constructor
  · have hnn : 0 ≤ W * (s - 1 / 2) ^ 2 := by positivity
    linarith
  · constructor
    · intro h
      have hz : W * (s - 1 / 2) ^ 2 = 0 := by linarith
      have hsq0 : (s - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hW.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro h
      rw [h]; ring

/-- **Migration Saturation Reversal Past 50%:**
For any global wealth `W > 0` and any migration shares `1/2 ≤ s₁ < s₂`, migrating more of
TradFi on-chain strictly **reduces** both absolute cross-venue turnover `s(1 - s)W` and per-unit
yield retention `1 - s`, collapsing identically to `0` at full migration (`s = 1`). -/
theorem sovereign_migration_strictly_degrades_past_half
    {W s₁ s₂ : ℝ} (hW : 0 < W) (h1 : (1 / 2 : ℝ) ≤ s₁) (hlt : s₁ < s₂) :
    s₂ * (1 - s₂) * W < s₁ * (1 - s₁) * W ∧
    1 - s₂ < 1 - s₁ ∧
    (1 : ℝ) * (1 - 1) * W = 0 := by
  have hdiff : s₁ * (1 - s₁) * W - s₂ * (1 - s₂) * W =
      W * (s₂ - s₁) * (s₁ + s₂ - 1) := by ring
  have hpos1 : 0 < s₂ - s₁ := by linarith
  have hpos2 : 0 < s₁ + s₂ - 1 := by linarith
  have hprod : 0 < W * (s₂ - s₁) * (s₁ + s₂ - 1) := by positivity
  refine ⟨by linarith, by linarith, by ring⟩

/-- **Per-Unit Yield Collapse in Any Finite External Market:**
At fixed finite external market depth `D_ext > 0`, any per-unit yield proportional to
`D_eff(κ * L, D_ext) / L` converges to `0` as on-chain liquidity `L → ∞`. -/
theorem saturated_yield_tendsto_zero {c κ D_ext : ℝ} (hκ : 0 < κ) (hExt : 0 < D_ext) :
    Filter.Tendsto (fun L : ℝ => c * effectiveDepth (κ * L) D_ext / L)
      Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun L : ℝ => κ * L + D_ext) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id) tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun L : ℝ => (c * κ * D_ext) / (κ * L + D_ext))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlin
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  unfold effectiveDepth
  have hsum : κ * L + D_ext ≠ 0 := by linarith [mul_pos hκ hL]
  field_simp [hL.ne', hsum]

/-- Explicit instantiation of the sovereign migration saturation theorem at BlackRock's
`$319 trillion` global equity + fixed-income baseline (p. 10). -/
theorem blackrock_319T_migration_saturation (s c κ D_ext : ℝ) (hκ : 0 < κ) (hExt : 0 < D_ext) :
    let W : ℝ := 319000000000000
    (s * (1 - s) * W ≤ W / 4 ∧ (s * (1 - s) * W = W / 4 ↔ s = 1 / 2)) ∧
    Filter.Tendsto (fun L : ℝ => c * effectiveDepth (κ * L) D_ext / L)
      Filter.atTop (nhds 0) := by
  exact ⟨sovereign_share_max_at_half (by norm_num) s, saturated_yield_tendsto_zero hκ hExt⟩

end SovereignMigrationSaturation

section OmittedLVRAndFeeCompression

/-- Exact concentrated-liquidity (CLMM) arbitrageur extraction moving the pool's square-root
price from `s₀` to `s₁` against external square-root price `s_ext` with liquidity `Lv3`:
arbitrageur buys `Δx = Lv3 * (1/s₀ - 1/s₁)` base valued at `s_ext^2` and pays
`Δy = Lv3 * (s₁ - s₀)` quote. -/
noncomputable def clmmArbProfit (Lv3 s₀ s₁ s_ext : ℝ) : ℝ :=
  Lv3 * (1 / s₀ - 1 / s₁) * s_ext ^ 2 - Lv3 * (s₁ - s₀)

/-- **Exact In-Range CLMM LVR Theorem:**
When the external square-root price `s_ext` remains inside the active tick range (`s₁ = s_ext`),
arbitrageur extraction equals `Lv3 * (s_ext - s₀)^2 / s₀` identically, and is strictly positive
for every nonzero move `s_ext ≠ s₀` when `Lv3 > 0`. -/
theorem clmm_inRange_exact_lvr {Lv3 s₀ s_ext : ℝ} (hs₀ : 0 < s₀) (hs_ext : 0 < s_ext) :
    clmmArbProfit Lv3 s₀ s_ext s_ext = Lv3 * (s_ext - s₀) ^ 2 / s₀ ∧
    (0 < Lv3 → s_ext ≠ s₀ → 0 < clmmArbProfit Lv3 s₀ s_ext s_ext) := by
  have heq : clmmArbProfit Lv3 s₀ s_ext s_ext = Lv3 * (s_ext - s₀) ^ 2 / s₀ := by
    unfold clmmArbProfit
    field_simp [hs₀.ne', hs_ext.ne']
  refine ⟨heq, fun hL hne => ?_⟩
  rw [heq]
  have hsq : 0 < (s_ext - s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

/-- **Burn-Only Permanent-Shock Impossibility:**
When fee/burn revenue scales linearly with shock magnitude (`α * f * D * |ε|`) while LVR scales
quadratically (`(D / 2) * ε^2`), every permanent shock satisfying `|ε| > 2 * α * f` yields
strictly negative net LP/protocol P&L. -/
theorem burnOnly_permanent_shock_neg {D α f ε : ℝ}
    (hD : 0 < D) (hbig : 2 * α * f < |ε|) (hε : ε ≠ 0) :
    α * f * D * |ε| - (D / 2) * ε ^ 2 < 0 := by
  have habs : 0 < |ε| := abs_pos.mpr hε
  have hsq : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
  rw [hsq]
  have hfac : α * f * D * |ε| - (D / 2) * (|ε| * |ε|) =
      (D / 2) * |ε| * (2 * α * f - |ε|) := by ring
  rw [hfac]
  have hpos : 0 < (D / 2) * |ε| := by positivity
  nlinarith

/-- **Regime-Invariant Multiperiod LVR Break-Even:**
Over any positive horizon `T ≥ 1`, multiperiod net P&L `T * (c_rev * D * ε) - T * ((D/2) * m^2 * ε^2)`
is strictly positive if and only if `ε < 2 * c_rev / m^2`. Extending the time horizon `T → ∞`
never rescues a regime where `ε ≥ 2 * c_rev / m^2`. -/
theorem multiperiod_lvr_regime_invariant {T : ℕ} (hT : 1 ≤ T)
    {D c_rev m ε : ℝ} (hD : 0 < D) (hm : 0 < m) (hε : 0 < ε) :
    0 < (T : ℝ) * (c_rev * D * ε) - (T : ℝ) * ((D / 2) * m ^ 2 * ε ^ 2) ↔
      ε < 2 * c_rev / m ^ 2 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hm2 : 0 < m ^ 2 := by positivity
  have hfac :
      (T : ℝ) * (c_rev * D * ε) - (T : ℝ) * ((D / 2) * m ^ 2 * ε ^ 2) =
      ((T : ℝ) * (D / 2) * ε) * (2 * c_rev - m ^ 2 * ε) := by ring
  rw [hfac]
  have hpos : 0 < (T : ℝ) * (D / 2) * ε := by positivity
  rw [mul_pos_iff_of_pos_left hpos, lt_div_iff₀ hm2]
  constructor <;> intro h <;> nlinarith

/-- **Fee-Compression Revenue Paradox (Formalizing pp. 16, 18, 19):**
If per-transaction fee drops by factor `k > 0` while paid transaction volume scales by factor
`g > 0`, gross fee revenue strictly **falls** whenever `g * k < 1` (and strictly rises iff
`1 < g * k`). Thus fee compression destroys fee/burn revenue unless paid volume growth strictly
exceeds `1 / k`. -/
theorem fee_compression_reduces_revenue {V p g k : ℝ} (hV : 0 < V) (hp : 0 < p) :
    ((g * V) * (k * p) < V * p ↔ g * k < 1) ∧
    (V * p < (g * V) * (k * p) ↔ 1 < g * k) := by
  have hVp : 0 < V * p := mul_pos hV hp
  have hrew : (g * V) * (k * p) = (g * k) * (V * p) := by ring
  rw [hrew]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith

end OmittedLVRAndFeeCompression

end BlackRockAudit
