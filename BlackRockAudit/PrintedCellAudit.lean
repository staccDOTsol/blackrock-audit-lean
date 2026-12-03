import Mathlib.Tactic
import BlackRockAudit.Data

/-!
# Verbatim Printed-Cell Audit and Internal Document Contradictions

This module separates two distinct classes of defects from the unconditional half-ULP
impossibilities in `HalfULPImpossibilities.lean`:
1. **Exact Printed-Cell Arithmetic (`ℚ`):** Verifies the exact products and quotients of
   BlackRock's printed cells in Figure 11 (showing directional rounding breaches on TRX, SOL,
   and HYPE, printed-cell division mismatches on AVAX and BNB, exact `62,500x` on XRP, and the
   clean ETH control row). Note that single-row half-ULP intervals individually overlap if
   computed from unrounded backend feeds; this module documents the exact printed-cell values
   without overclaiming half-ULP impossibility where overlap exists.
2. **Direct Same-Page & Definitional Contradictions:**
   * **Page 10 prose vs. Figure 7 chart (same page):** Prose reports Solana RWA share as `8%`,
     Figure 7 directly below prints `7%` (`8 ≠ 7`), and the seven printed RWA pie shares sum to
     `99%` (`≠ 100%`), whereas the stablecoin pie on the same chart sums to `100%`.
   * **Page 6 L2 definition vs. Figures 4 & 5 footnote classification:** Formal predicate logic
     proof (`¬ ∃ P`) that no L2 predicate requiring Ethereum L1 data availability and settlement
     can include a chain lacking those properties (specifically Polygon PoS, grouped under
     "major L2s" in Figs. 4 and 5 footnotes on pp. 8 and 9).
-/

namespace BlackRockAudit

section PrintedCellArithmetic

/-- **TRX printed cells:** `$0.30 * 94,423M = $28.3269B` (`< $28.5B`, breaching nearest-billion
rounding to `$29B` by `$673.1M`), yielding `< 79.8x` rather than printed `81x`. -/
theorem trx_printed_cells :
    trxPriceQ * trxCircMQ = 283269 / 10 ∧
    trxAdjMC_MQ - trxPriceQ * trxCircMQ = 6731 / 10 ∧
    trxPriceQ * trxCircMQ < 28500 ∧
    (trxPriceQ * trxCircMQ) / trxRevMQ < 798 / 10 := by
  unfold trxPriceQ trxCircMQ trxAdjMC_MQ trxRevMQ
  norm_num

/-- **SOL printed cells:** `$96 * 590M = $56.64B` (`> $56.5B`, truncated down to `$56B`), while
`$96 * 636M = $61.056B` and exact adjusted multiple is `> 198.8x` vs. printed `198x`. -/
theorem sol_printed_cells :
    solPriceQ * solCircMQ = 56640 ∧
    solPriceQ * solCircMQ > 56500 ∧
    solPriceQ * solAdjMQ = 61056 ∧
    (solPriceQ * solAdjMQ) / solRevMQ > 1988 / 10 := by
  unfold solPriceQ solCircMQ solAdjMQ solRevMQ
  norm_num

/-- **HYPE printed cells:** Asymmetric directional rounding on the same row:
`$88 * 302M = $26.576B` rounded UP to `$27B`, while `$88 * 540M = $47.52B > $47.5B` rounded
DOWN to `$47B`; exact `1,000M` hard-cap multiple exceeds `117.6x`. -/
theorem hype_printed_cells :
    hypePriceQ * hypeCircMQ = 26576 ∧
    hypePriceQ * hypeAdjMQ = 47520 ∧
    hypePriceQ * hypeAdjMQ > 47500 ∧
    hypeCapMQ - hypeAdjMQ = 460 ∧
    (hypePriceQ * hypeCapMQ) / hypeRevMQ > 1176 / 10 := by
  unfold hypePriceQ hypeCircMQ hypeAdjMQ hypeCapMQ hypeRevMQ
  norm_num

/-- **AVAX printed cells:** Printed `$4B / $4M = 1,000x ≠ 940x`, exact adjusted multiple is
`1,006.7625x`, exact circulating multiple is `949.05x ≠ 940x`, and full `720M` hard-cap multiple
is `1,539x` exactly. -/
theorem avax_printed_cells :
    avaxAdjMC_MQ / avaxRevMQ = 1000 ∧
    avaxAdjMC_MQ / avaxRevMQ ≠ avaxMultQ ∧
    (avaxPriceQ * avaxAdjMQ) / avaxRevMQ = 402705 / 400 ∧
    (avaxPriceQ * avaxCircMQ) / avaxRevMQ = 37962 / 40 ∧
    (avaxPriceQ * avaxCapMQ) / avaxRevMQ = 1539 := by
  unfold avaxAdjMC_MQ avaxRevMQ avaxMultQ avaxPriceQ avaxAdjMQ avaxCircMQ avaxCapMQ
  norm_num

/-- **BNB printed cells:** Printed `$93B / $225M = 413.33x ≠ 411x` and exact
`($704 * 132M) / $225M > 413x ≠ 411x`. -/
theorem bnb_printed_cells :
    bnbAdjMC_MQ / bnbRevMQ = 1240 / 3 ∧
    (bnbPriceQ * bnbAdjMQ) / bnbRevMQ > 413 ∧
    bnbAdjMC_MQ / bnbRevMQ ≠ bnbMultQ := by
  unfold bnbAdjMC_MQ bnbRevMQ bnbPriceQ bnbAdjMQ bnbMultQ
  norm_num

/-- **XRP printed cells:** Printed `$125B / $2M = 62,500x` (`62,491.25x` exact adjusted;
`39,594.375x` circulating), with `36,635M` escrow/corporate tokens added to adjusted supply. -/
theorem xrp_printed_cells :
    xrpAdjMC_MQ / xrpRevMQ = 62500 ∧
    (xrpPriceQ * xrpAdjMQ) / xrpRevMQ = 6249125 / 100 ∧
    (xrpPriceQ * xrpCircMQ) / xrpRevMQ = 39594375 / 1000 ∧
    xrpAdjMQ - xrpCircMQ = 36635 := by
  unfold xrpAdjMC_MQ xrpRevMQ xrpPriceQ xrpAdjMQ xrpCircMQ
  norm_num

/-- **ETH printed cells (clean control):** `$2,252 * 122M = $274.744B` rounds cleanly to `$275B`,
and `$275B / $207M ∈ (1328, 1329)`. -/
theorem eth_printed_control :
    ethPriceQ * ethCircMQ = 274744 ∧
    ethAdjMC_MQ / ethRevMQ > 1328 ∧
    ethAdjMC_MQ / ethRevMQ < 1329 := by
  unfold ethPriceQ ethCircMQ ethAdjMC_MQ ethRevMQ
  norm_num

end PrintedCellArithmetic

section InternalDocumentContradictions

/-- **Same-Page Internal Contradiction (p. 10 Prose vs. Fig. 7 Chart):**
1. Page 10 prose prints Solana's RWA share as `8%`, while Figure 7 on page 10 prints `7%`.
2. Figure 7's seven RWA shares (`41 + 16 + 12 + 10 + 10 + 7 + 3`) sum to `99% ≠ 100%`,
   whereas replacing `7%` with prose's `8%` restores `100%`.
3. By contrast, Figure 7's seven stablecoin shares (`48 + 32 + 5 + 5 + 4 + 2 + 4`) sum to `100%`.
4. Page 10 prose prints stablecoin total as `~$300B` while Fig. 7 directly below prints `$297B`
   (`$3B` discrepancy). -/
theorem page10_fig7_internal_contradiction :
    (8 : ℕ) ≠ 7 ∧
    41 + 16 + 12 + 10 + 10 + 7 + 3 = 99 ∧
    41 + 16 + 12 + 10 + 10 + 7 + 3 ≠ 100 ∧
    41 + 16 + 12 + 10 + 10 + 8 + 3 = 100 ∧
    48 + 32 + 5 + 5 + 4 + 2 + 4 = 100 ∧
    300 - 297 = 3 := by
  norm_num

/-- **Definitional L2 Predicate Inconsistency (p. 6 vs. Figs. 4 & 5 Footnotes on pp. 8 & 9):**
For any chain type `Chain`, if Ethereum L2 membership requires Ethereum L1 data availability and
settlement (`UsesEthL1DAAndSettlement`, per p. 6), then no predicate `IsEthL2 : Chain → Prop` can
simultaneously satisfy that definitional criterion and include a chain `c` (such as Polygon PoS,
an independent Proof-of-Stake sidechain) for which `¬ UsesEthL1DAAndSettlement c`. -/
theorem l2_taxonomy_predicate_inconsistent
    {Chain : Type*} (UsesEthL1DAAndSettlement : Chain → Prop) (polygonPoS : Chain)
    (hsidechain : ¬ UsesEthL1DAAndSettlement polygonPoS) :
    ¬ ∃ IsEthL2 : Chain → Prop,
      (∀ c, IsEthL2 c → UsesEthL1DAAndSettlement c) ∧
      IsEthL2 polygonPoS := by
  rintro ⟨IsEthL2, hdef, hmem⟩
  exact hsidechain (hdef polygonPoS hmem)

end InternalDocumentContradictions

end BlackRockAudit
