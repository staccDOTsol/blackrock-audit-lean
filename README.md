# blackrock-audit-lean

Machine-checked Lean 4 (`v4.36.0` + Mathlib) formal refutation of BlackRock Digital Assets Research, *Smart Contract Blockchains* (`CE1226-MH-6102691-EXP1227`, 20 pp., PowerPoint export dated Dec. 1, 2026).

Page 20 of the document explicitly states:

> "This material is not intended to be relied upon as a forecast, research or investment advice, and is not a recommendation, offer or solicitation to buy or sell any securities or to adopt any investment strategy."

This repository verifies **42 zero-sorry theorems** across three independent tiers, separating:
1. **Unconditional half-ULP impossibility theorems (`¬ ∃`)** quantified over *all* real unrounded numbers consistent with BlackRock's printed display precision (no unrounded backing spreadsheet can rescue a failure in this tier).
2. **Exact verbatim printed-cell checks (`ℚ`) and same-page / definitional contradictions** inside the paper itself.
3. **Self-contained formal tokenomics impossibility theorems** refuting the paper's core claims on burn wealth creation, `$319T` TradFi migration scaling, omitted CLMM Loss-Versus-Rebalancing (LVR), and fee compression (extending the framework in [`staccDOTsol/cascades-lean`](https://github.com/staccDOTsol/cascades-lean)).

Every theorem compiles with **zero `sorryAx`** and depends strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

## Quick Reproduction

```bash
git clone https://github.com/staccDOTsol/blackrock-audit-lean.git
cd blackrock-audit-lean
lake exe cache get
lake build
lake env lean BlackRockAudit/Verify.lean
```

## Module Map

| File | Scope |
| :--- | :--- |
| `BlackRockAudit/Data.lean` | Verbatim printed cells from Figs. 7, 8, 9, and 11 (pp. 10, 14, 15, 18) and the closed half-ULP interval predicate `InHalfULP x printed step`. |
| `BlackRockAudit/HalfULPImpossibilities.lean` | 18 unconditional half-ULP theorems (`¬ ∃` and `∀`) holding across every real unrounded input inside BlackRock's rounding boxes. |
| `BlackRockAudit/PrintedCellAudit.lean` | 9 exact rational printed-cell audits plus page-10 chart/prose and page-6 L2 predicate contradictions. |
| `BlackRockAudit/TokenomicsImpossibilities.lean` | 15 self-contained formal theorems on zero-sum burn conservation, `$319T` migration saturation, CLMM LVR, and fee-compression revenue collapse. |
| `BlackRockAudit/Verify.lean` | Complete `#print axioms` audit for all 42 theorems (enforced in CI via `ci/lean.yml`). |

## Key Machine-Checked Results

### Tier A: Unconditional Half-ULP Impossibilities (No Unrounded Data Can Rescue)

| Theorem | Proven Result (Universal Across Entire Closed Half-ULP Box) |
| :--- | :--- |
| `hype_staked_exceeds_circulating_irrefutable` | Both Fig. 8 (p. 14 fn. ‡) and Fig. 11 (p. 18 fn.) share the exact date **Oct. 31, 2026**. No unrounded `(price, circ, staked)` consistent with `$88`, `302M`, and `$39B` satisfies `staked / price ≤ circ`. |
| `hype_locked_tokens_must_be_staked` | Implied staked HYPE exceeds `143.8%` of circulating float, forcing at least `132.5M` locked non-circulating tokens to be actively staked (`> 80.48%` of the `540M` adjusted supply). |
| `hype_supply_conservation_irrefutable` | Under issuance-funded staking and burns bounded by gross TTM revenue (`B ≤ R`, before all deductions), net issuance is strictly positive (`≥ $79.25M` via `hype_supply_conservation_gap`), contradicting net deflation (`≤ 0`, let alone `-1%`). |
| `staking_payout_exceeds_gross_rev_five_of_six` | On 5 of 6 staking chains (ETH `> 12.10x`, SOL `> 6.38x`, TRX `> 1.27x`, HYPE `> 1.10x`, AVAX `> 17.83x`), no unrounded realization permits gross TTM fee revenue to fund printed staking payouts (`y * S ≤ R`). |
| `trx_full_mc_zero_growth_irrefutable` | On TRX's `$29B` market cap base, `3.4%` payout minus 100% of gross TTM revenue leaves `≥ $599.25M` (`> +2.03%` of market cap), breaching the `+0.5%` ceiling of printed `0%` supply growth. |
| `fig9_fig11_bridge_irrefutable_six_of_seven` | Annualized Fig. 9 `(TPS * avgFee * 365d)` cannot equal Fig. 11 TTM revenue on 6 of 7 chains: ETH (`> 1.27x`), SOL (`< 0.47x`), BNB (`> 2.59x`), TRX (`> 8.60x`), HYPE (`< 0.014x`), and XRP (`< 0.15x`). Only AVAX overlaps (`avax_fig9_fig11_overlaps`). |
| `negative_net_protocol_earnings_irrefutable` | Annual USD supply dilution strictly exceeds gross TTM revenue on all four positive-issuance chains: ETH (`> 6.59x`, net `< -$1,160M`), SOL (`> 6.90x` adj / `> 6.40x` circ, net `< -$1,816M`), AVAX (`> 13.40x`, net `< -$55.8M`), and XRP (`> 2,240x` adj / `> 1,419x` circ, net `< -$5,599M`). |
| `sol_real_after_tax_yield_negative_irrefutable` | At 40.8% U.S. tax on staking rewards, real after-tax SOL yield is strictly negative across the entire Fig. 11 box even at **0% validator commission** (`< -0.56%`) and `< -0.86%` at 10% commission. |
| `bnb_autoburn_dominance_irrefutable` | Organic `10%` gas-fee burn accounts for `< 0.33%` of BNB's `(8%)` contraction using Fig. 11 revenue and `< 0.86%` using Fig. 9 annualized fees (`> 99.1%` corporate Auto-Burn). |
| `xrp_p17_range_claim_irrefutable` | Page 17 states Fig. 11 multiples range "from ~60x for HYPE to ~1,300x for ETH", masking XRP as "N/M". Across the entire half-ULP box, XRP's adjusted multiple strictly exceeds `49,792x` (`> 37x` ETH's maximum possible `< 1,337x`), and circulating alone exceeds `31,548x`. |
| `fdv_hardcap_multiples_irrefutable` | Including excluded hard-cap tokens forces HYPE (`1B` cap, `≥ 459.5M` excluded) `> 116.9x` (`> 1.84x` printed `63x` ceiling) and AVAX (`720M` cap, `≥ 248.5M` excluded) `> 1,367x` (`> 1.45x` printed `940x` ceiling). |

### Tier B: Printed-Cell Checks & Same-Page Contradictions

| Theorem | Proven Result |
| :--- | :--- |
| `trx_printed_cells`, `sol_printed_cells`, `hype_printed_cells`, `avax_printed_cells`, `bnb_printed_cells`, `xrp_printed_cells`, `eth_printed_control` | Exact `ℚ` verification of printed Figure 11 rows: TRX (`$28.3269B` vs. `$29B`), SOL (`$56.64B` truncated to `$56B`), HYPE asymmetric rounding (`$26.576B` up to `$27B`, `$47.52B` down to `$47B`), AVAX (`$4B / $4M = 1,000x ≠ 940x`), BNB (`413.33x ≠ 411x`), XRP (`62,500x` exact), and clean ETH control (`$274.744B -> $275B`). Single-row half-ULP intervals individually overlap if computed from unrounded feeds; this repository explicitly distinguishes printed-cell arithmetic from Tier A half-ULP impossibilities. |
| `page10_fig7_internal_contradiction` | On page 10 alone, prose prints Solana RWA share as `8%` while Fig. 7 directly below prints `7%` (`8 ≠ 7`), Fig. 7's seven RWA shares sum to `99% ≠ 100%` (whereas restoring `8%` yields `100%`), stablecoin shares sum cleanly to `100%`, and prose's `~$300B` disagrees with Fig. 7's `$297B`. |
| `l2_taxonomy_predicate_inconsistent` | Formal predicate-logic refutation (`¬ ∃ IsEthL2`): any L2 definition requiring Ethereum L1 data availability and settlement (p. 6) cannot admit an independent PoS sidechain such as Polygon PoS (grouped under "major L2s" in Figs. 4 and 5 footnotes on pp. 8 and 9). |

### Tier C: Formal Tokenomics Impossibilities

| Theorem | Proven Result |
| :--- | :--- |
| `closed_system_zero_sum`, `no_strictly_positive_closed_system`, `burn_conserves_total_backing`, `net_deflation_iff_burn_gt_issuance` | Zero-sum reserve conservation in closed systems and aggregate backing invariance `(S₀ - B) * (R₀ / (S₀ - B)) = R₀`: token burns redistribute existing claims rather than creating external wealth. |
| `sovereign_share_effectiveDepth`, `sovereign_share_max_at_half`, `sovereign_migration_strictly_degrades_past_half`, `saturated_yield_tendsto_zero`, `blackrock_319T_migration_saturation` | Under finite external market depth (instantiated at BlackRock's `$319T` baseline on p. 10), harmonic cross-venue depth `s(1 - s)W` peaks uniquely at `s = 1/2`. Moving past `50%` TradFi migration strictly reduces both absolute arbitrage volume and per-unit yield (`1 - s -> 0`), with yield converging to `0` as `L -> ∞`. |
| `clmm_inRange_exact_lvr`, `burnOnly_permanent_shock_neg`, `multiperiod_lvr_regime_invariant` | Exact concentrated-liquidity LVR `L_v3 (s_ext - s₀)² / s₀`, strictly negative burn-only P&L whenever permanent shock `|ε| > 2 α f`, and horizon-invariant break-even `ε < 2 c_rev / m²` for all `T ≥ 1`. |
| `fee_compression_reduces_revenue` | Under fee compression by factor `k ∈ (0, 1)` and volume growth `g > 0`, gross fee revenue strictly falls iff `g * k < 1`. |

## Epistemic Boundaries

* Every theorem in Tier A states its exact domain (closed half-ULP rounding boxes around BlackRock's printed cells and explicit footnote dates). Where an accounting discrepancy could arise from period mismatch (e.g., Fig. 9 Oct. 2026 run-rate vs. Fig. 11 TTM through Sept. 2026), the theorem strictly proves non-reconciliation of the two published tables rather than asserting identical measurement windows.
* Every theorem in Tier C holds under its explicit mathematical assumptions (closed conservation, two-venue harmonic impact, frictionless in-range CLMM arbitrage, linear-vs-quadratic fee/LVR scaling).
* This repository is a formal mathematical and technical audit, not legal or investment advice.

## License

MIT License. Copyright (c) 2026 Jarett Dunn.
