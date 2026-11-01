import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section04
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReasLib.Analysis.SpecialFunctions.ExponentialEquation
import ReasLib.Analysis.SpecialFunctions.Logarithm
import ReasLib.MergeRecovery.PrivateAccess

section

section Chap05
section Section04

open Set Filter

/- Proposition 5.4.1. There exists a unique function `L : (0,∞) → ℝ` such that
`(i)` `L 1 = 0`; `(ii)` `L` is differentiable with derivative `1/x`; `(iii)`
`L` is strictly increasing, bijective, and `L x → -∞` as `x → 0⁺` while
`L x → ∞` as `x → ∞`; `(iv)` `L (x*y) = L x + L y` for `x,y > 0`; `(v)` for
rational `q` and `x > 0`, `L (x^q) = q * L x`. -/
lemma exp_mul_rpow (x y : ℝ) : Real.exp (x * y) = (Real.exp x) ^ y := by
  simpa using Real.exp_mul x y

/- See Proposition 5.4.3 (ii). If `x > 0`, then `ln (x^y) = y * ln x`. -/
lemma log_rpow_pos (x y : ℝ) (hx : 0 < x) : Real.log (x ^ y) = y * Real.log x := by
  simpa using (Real.log_rpow (x := x) (y := y) hx)

end Section04
end Chap05
