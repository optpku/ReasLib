/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex powers along the real line

Differentiation of `x ↦ (x : ℂ) ^ r` on both open rays, including exponent zero.
-/

public section

namespace Complex

theorem hasDerivAt_ofReal_cpow {x : ℝ} (hx : x ≠ 0) (r : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · simp [hr, hasDerivAt_const]
  exact hasDerivAt_ofReal_cpow_const hx hr

theorem continuousOn_ofReal_cpow_of_zero_notMem {r : ℂ} {s : Set ℝ} (hs : 0 ∉ s) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ r) s :=
  fun _ hx ↦ (hasDerivAt_ofReal_cpow (ne_of_mem_of_not_mem hx hs) r).continuousAt.continuousWithinAt

theorem continuousOn_deriv_ofReal_cpow (r : ℂ) {s : Set ℝ} (hs : 0 ∉ s) :
    ContinuousOn (deriv (fun t : ℝ ↦ (t : ℂ) ^ r)) s :=
  (continuousOn_const.mul (continuousOn_ofReal_cpow_of_zero_notMem (r := r - 1) hs)).congr fun _ hx ↦
    (hasDerivAt_ofReal_cpow (ne_of_mem_of_not_mem hx hs) r).deriv

end Complex
