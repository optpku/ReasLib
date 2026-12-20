/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Convex.Conjugate.Attained
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unique minimizers of augmented block objectives

An augmented block objective adds a multiplier pairing and a unit quadratic
penalty, both in the displacement from an arbitrary center. In a
finite-dimensional real inner product space, a continuous convex cost
with minimum value zero at the origin yields a unique finite minimizer
for every center and multiplier. The quadratic supplies coercivity and
strict convexity.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace ConsensusADMM.FiniteObjectivesAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every augmented block problem has a unique finite minimizer, for all
centers and multipliers, with the affine multiplier term and unit quadratic penalty. -/
def UniqueAugmentedMinimizers (f : E → ℝ) : Prop :=
  ∀ center dual, ∃! p, Function.toEReal f p ≠ ⊤ ∧ Function.toEReal f p ≠ ⊥ ∧ ∀ z,
    Function.toEReal f p + ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
      Function.toEReal f z + ((inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal)

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, a continuous convex objective
vanishing and minimized at zero has a unique finite minimizer for every unit-penalty
augmented block problem. Quadratic regularization supplies coercivity. -/
theorem uniqueAugmented_of_nonnegative (f : E → ℝ) (hc : Continuous f)
    (hf : ConvexOn ℝ univ f) (h0 : f 0 = 0) (hpos : ∀ x, 0 ≤ f x) :
    UniqueAugmentedMinimizers f := by
  intro center dual
  let H : E → ℝ := fun x ↦ f x + ‖x‖ ^ 2 / 2
  have hH : SmoothInterpolation.QuadraticCore H 1 := by
    refine ⟨by norm_num, hc.add ((continuous_norm.pow 2).div_const 2), ?_, ?_, ?_⟩
    · rw [strongConvexOn_iff_convex]
      convert hf using 1
      ext x
      dsimp [H]
      ring
    · simp [H, h0]
    · intro x
      dsimp [H]
      linarith [hpos x]
  obtain ⟨p, hp⟩ := hH.exists_minimizer (center - dual)
  have identity (x : E) :
      f x + (inner ℝ dual (x - center) + ‖x - center‖ ^ 2 / 2) =
        H x - inner ℝ (center - dual) x +
          (‖center‖ ^ 2 / 2 - inner ℝ dual center) := by
    dsimp [H]
    rw [inner_sub_right, inner_sub_left, norm_sub_sq_real, real_inner_comm x center]
    ring
  refine ⟨p, ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩, ?_⟩
  · intro z
    simp only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, identity]
    linarith [hp z]
  · intro z hz
    have hzp : H z - inner ℝ (center - dual) z ≤ H p - inner ℝ (center - dual) p := by
      simpa only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
        identity, add_le_add_iff_right] using hz.2.2 p
    have hb := SmoothInterpolation.strong_minimum_bound
      (hH.tilt_stronglyConvex (center - dual)) hp z
    have hn : ‖z - p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z - p‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

end ConsensusADMM.FiniteObjectivesAndGrowth
