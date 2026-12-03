import Mathlib.Tactic

/-!
# Verbatim Data and Half-ULP Rounding Intervals

Target document: BlackRock Digital Assets Research, *Smart Contract Blockchains*,
`CE1226-MH-6102691-EXP1227` (20 pp., PowerPoint export dated Dec 1, 2026).

Every constant below is transcribed verbatim from Figures 7, 8, 9, and 11
(pp. 10, 14, 15, and 18).

Key footnote dates established directly in the source document:
* Figure 8 footnote ‡ (p. 14): Staked values are valued at **Oct. 31, 2026** prices.
* Figure 11 footnote (p. 18): Token price and supply calculations are as of **Oct. 31, 2026**.
* Figure 11 footnote † (p. 18): TTM revenue is through **Sept. 2026**, gross before deducting
  deployer fee shares, priority fees paid to validators, and staking/other token-based incentives.
* Figure 9 footnotes *, ‡ (p. 15): Observed TPS and provider-defined avg. fee/tx are averages
  during **Oct. 2026**.
-/

namespace BlackRockAudit

/-- Closed half-ULP rounding interval around a printed decimal cell `printed`
with display step `step`: `printed - step / 2 ≤ x ≤ printed + step / 2`.
Using closed endpoints makes every non-existence (`¬ ∃`) proof strictly stronger
than half-open round-half-up or round-half-to-even conventions. -/
def InHalfULP (x printed step : ℝ) : Prop :=
  printed - step / 2 ≤ x ∧ x ≤ printed + step / 2

/-- Seconds in a 365-day year divided by `10^6`, so `TPS * avgFeeUSD * secYrM`
is annualized gross fee flow in USD millions. -/
noncomputable def secYrM : ℝ := 31536 / 1000

/-- Exact rational counterpart of `secYrM` for printed-cell arithmetic checks. -/
def secYrMQ : ℚ := 31536 / 1000

section PrintedCellsRational

-- Figure 11 (p. 18), Figure 8 staked values (p. 14, in $M), Figure 9 TPS & avg fee (p. 15).
def ethPriceQ : ℚ := 2252
def ethCircMQ : ℚ := 122
def ethAdjMQ : ℚ := 122
def ethCircMC_MQ : ℚ := 275000
def ethAdjMC_MQ : ℚ := 275000
def ethYieldQ : ℚ := 26 / 1000
def ethDeltaCircQ : ℚ := 1 / 100
def ethRevMQ : ℚ := 207
def ethMultQ : ℚ := 1328
def ethStakedMQ : ℚ := 99000
def ethTPSQ : ℚ := 21
def ethFeeQ : ℚ := 4107 / 10000

def solPriceQ : ℚ := 96
def solCircMQ : ℚ := 590
def solAdjMQ : ℚ := 636
def solCircMC_MQ : ℚ := 56000
def solAdjMC_MQ : ℚ := 61000
def solYieldQ : ℚ := 49 / 1000
def solDeltaCircQ : ℚ := 4 / 100
def solRevMQ : ℚ := 307
def solMultQ : ℚ := 198
def solStakedMQ : ℚ := 41000
def solTPSQ : ℚ := 1790
def solFeeQ : ℚ := 25 / 10000

def bnbPriceQ : ℚ := 704
def bnbCircMQ : ℚ := 132
def bnbAdjMQ : ℚ := 132
def bnbAdjMC_MQ : ℚ := 93000
def bnbYieldQ : ℚ := 7 / 1000
def bnbDeltaCircQ : ℚ := -(8 / 100)
def bnbRevMQ : ℚ := 225
def bnbMultQ : ℚ := 411
def bnbStakedMQ : ℚ := 17000
def bnbTPSQ : ℚ := 119
def bnbFeeQ : ℚ := 1565 / 10000

def trxPriceQ : ℚ := 30 / 100
def trxCircMQ : ℚ := 94423
def trxAdjMC_MQ : ℚ := 29000
def trxYieldQ : ℚ := 34 / 1000
def trxDeltaCircQ : ℚ := 0
def trxRevMQ : ℚ := 355
def trxMultQ : ℚ := 81
def trxStakedMQ : ℚ := 14000
def trxTPSQ : ℚ := 154
def trxFeeQ : ℚ := 6320 / 10000

def hypePriceQ : ℚ := 88
def hypeCircMQ : ℚ := 302
def hypeAdjMQ : ℚ := 540
def hypeCapMQ : ℚ := 1000
def hypeCircMC_MQ : ℚ := 27000
def hypeAdjMC_MQ : ℚ := 47000
def hypeYieldQ : ℚ := 22 / 1000
def hypeDeltaCircQ : ℚ := -(1 / 100)
def hypeRevMQ : ℚ := 748
def hypeMultQ : ℚ := 63
def hypeStakedMQ : ℚ := 39000
def hypeTPSQ : ℚ := 5
def hypeFeeQ : ℚ := 569 / 10000

def xrpPriceQ : ℚ := 125 / 100
def xrpCircMQ : ℚ := 63351
def xrpAdjMQ : ℚ := 99986
def xrpCircMC_MQ : ℚ := 79000
def xrpAdjMC_MQ : ℚ := 125000
def xrpDeltaCircQ : ℚ := 5 / 100
def xrpRevMQ : ℚ := 2
def xrpTPSQ : ℚ := 28
def xrpFeeQ : ℚ := 2 / 10000

def avaxPriceQ : ℚ := 855 / 100
def avaxCircMQ : ℚ := 444
def avaxAdjMQ : ℚ := 471
def avaxCapMQ : ℚ := 720
def avaxAdjMC_MQ : ℚ := 4000
def avaxYieldQ : ℚ := 54 / 1000
def avaxDeltaCircQ : ℚ := 2 / 100
def avaxRevMQ : ℚ := 4
def avaxMultQ : ℚ := 940
def avaxStakedMQ : ℚ := 2000
def avaxTPSQ : ℚ := 3
def avaxFeeQ : ℚ := 415 / 10000

end PrintedCellsRational

end BlackRockAudit
