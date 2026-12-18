/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The truncated cubic on the real line

The outer derivative vanishes at the cutoff, so composition with the
positive part preserves differentiability there. Applying this twice
gives a twice continuously differentiable piecewise cubic.
-/

public section

namespace Real

open Set

theorem hasDerivAt_comp_max_zero {f g : ℝ → ℝ} (hg : g 0 = 0)
    (hf : ∀ u, HasDerivAt f (g u) u) (x : ℝ) :
    HasDerivAt (fun t => f (max t 0)) (g (max x 0)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, hg]
    refine (hasDerivAt_const x (f 0)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with u hu
    rw [max_eq_right (le_of_lt hu)]
  · rw [max_self]
    rw [← hasDerivWithinAt_univ, ← @Iic_union_Ici ℝ _ 0]
    apply HasDerivWithinAt.union
    · rw [hg]
      exact (hasDerivAt_const (0 : ℝ) (f 0)).hasDerivWithinAt.congr
        (fun u hu => by rw [max_eq_right hu]) (by rw [max_self])
    · exact (hf 0).hasDerivWithinAt.congr (fun u hu => by rw [max_eq_left hu]) (by rw [max_self])
  · rw [max_eq_left h.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with u hu
    rw [max_eq_left (le_of_lt hu)]

theorem hasDerivAt_max_zero_cube (t : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ 3) (3 * max t 0 ^ 2) t := by
  refine hasDerivAt_comp_max_zero (f := fun u => u ^ 3) (g := fun u => 3 * u ^ 2)
    (by norm_num) ?_ t
  intro u
  simpa using hasDerivAt_pow 3 u

theorem hasDerivAt_max_zero_cube_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => 3 * max u 0 ^ 2) (6 * max t 0) t := by
  refine hasDerivAt_comp_max_zero (f := fun u => 3 * u ^ 2) (g := fun u => 6 * u)
    (by norm_num) ?_ t
  intro u
  convert! (hasDerivAt_pow 2 u).const_mul (3:ℝ) using 1
  norm_num
  ring

theorem contDiff_max_zero_cube : ContDiff ℝ 2 (fun u : ℝ => max u 0 ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (hasDerivAt_max_zero_cube u).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun u : ℝ => max u 0 ^ 3) = fun u => 3 * max u 0 ^ 2 from
    funext fun u => (hasDerivAt_max_zero_cube u).deriv, contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_max_zero_cube_deriv u).differentiableAt, ?_⟩
  rw [show deriv (fun u : ℝ => 3 * max u 0 ^ 2) = fun u => 6 * max u 0 from
    funext fun u => (hasDerivAt_max_zero_cube_deriv u).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

end Real
