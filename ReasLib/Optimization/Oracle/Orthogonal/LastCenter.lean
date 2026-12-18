/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The final incomplete block for the center bounds
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace

variable {d k j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Trace

variable (w : Trace E d 0) {u : E}

theorem terminal (hu : w.Free u) :
    Fits w (p 0) (fun x => ⟪u,x⟫) ∧ w.Near (-u) ∧ ⟪u,-u⟫ ≤ -1 := by
  have h : p 0 = 1 := by norm_num [p,A,s]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp [inner_add_right, real_inner_smul_right]
  · intro x y
    rw [← inner_sub_right, h]
    simpa only [hu.1] using real_inner_le_norm u (x-y)
  · intro j hj
    rw [hu.2 j hj]
    exact H_pos _
  · intro j hj
    by_cases hz : j = 0
    · subst j
      refine ⟨0, ?_, ?_, by simp, by simp⟩
      · simp [mass]
      norm_num [rad, s, hu.1]
    refine ⟨-u, ?_, ?_, ?_, ?_⟩
    · have he : (0.67539 : ℝ)^(2*j) ≤ (0.67539:ℝ)^2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [norm_neg, hu.1, show s 0 = 1 by simp [s], one_pow, mul_one]
      unfold mass
      rw [le_div_iff₀ (by norm_num)]
      linarith only [he]
    · rw [sub_self, norm_zero]
      unfold rad s
      positivity
    · intro _
      norm_num [mass,s,hu.1]
    · intro i hi
      rw [inner_neg_left, hu.2 i (by omega), neg_zero]
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, hu.1, one_pow]

end Trace

end ValueAdversary.Orthogonal.Centers
