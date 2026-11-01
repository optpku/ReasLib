import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section03
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import ReasLib.Analysis.Calculus.DerivativeTest
import ReasLib.Analysis.Calculus.IteratedDeriv
import ReasLib.Analysis.Calculus.Taylor
import ReasLib.Analysis.Real.Interval
import ReasLib.MergeRecovery.PrivateAccess

section

open Set SignType

section Chap04
section Section03

/- Definition 4.3.1: For an `n`-times differentiable function `f` near
`x0 ∈ ℝ`, the nth-order Taylor polynomial at `x0` is
`P_n^{x0}(x) = ∑_{k=0}^n f^(k)(x0) / k! * (x - x0)^k`. -/
lemma abs_sub_le_of_mem_interval {x x0 y : ℝ}
    (hy : y ∈ Set.Icc (min x x0) (max x x0)) : |y - x0| ≤ |x - x0| := by
  classical
  by_cases hx : x ≤ x0
  · have hmin : min x x0 = x := min_eq_left hx
    have hmax : max x x0 = x0 := max_eq_right hx
    have hy' : x ≤ y ∧ y ≤ x0 := by simpa [hmin, hmax] using hy
    have hy_le : y ≤ x0 := hy'.2
    have hy_ge : x ≤ y := hy'.1
    have hy_nonneg : 0 ≤ x0 - y := sub_nonneg.mpr hy_le
    have hx_nonneg : 0 ≤ x0 - x := sub_nonneg.mpr hx
    have hcmp : x0 - y ≤ x0 - x := by
      linarith
    have hy_abs : |y - x0| = x0 - y := by
      have : |x0 - y| = x0 - y := abs_of_nonneg hy_nonneg
      simpa [abs_sub_comm] using this
    have hx_abs : |x - x0| = x0 - x := by
      have : |x0 - x| = x0 - x := abs_of_nonneg hx_nonneg
      simpa [abs_sub_comm] using this
    simpa [hy_abs, hx_abs] using hcmp
  · have hx' : x0 ≤ x := le_of_lt (not_le.mp hx)
    have hmin : min x x0 = x0 := min_eq_right hx'
    have hmax : max x x0 = x := max_eq_left hx'
    have hy' : x0 ≤ y ∧ y ≤ x := by simpa [hmin, hmax] using hy
    have hy_le : y ≤ x := hy'.2
    have hy_ge : x0 ≤ y := hy'.1
    have hy_nonneg : 0 ≤ y - x0 := sub_nonneg.mpr hy_ge
    have hx_nonneg : 0 ≤ x - x0 := sub_nonneg.mpr hx'
    have hcmp : y - x0 ≤ x - x0 := by
      linarith
    have hy_abs : |y - x0| = y - x0 := by
      simp [abs_of_nonneg hy_nonneg]
    have hx_abs : |x - x0| = x - x0 := by
      simp [abs_of_nonneg hx_nonneg]
    simpa [hy_abs, hx_abs] using hcmp

/- Points sufficiently close to `x₀` stay inside `(a, b)`, and the whole interval between
them and `x₀` also lies in `(a, b)`. -/
end Section03
end Chap04
