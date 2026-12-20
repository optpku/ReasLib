/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.InnerProductSpace.OrthantProjection
public import ReasLib.Optimization.Duality.FeasibleSet
public import ReasLib.Optimization.NonnegativeOrthant.CriticalPoint
import Mathlib.Tactic.Linarith

/-!
# Projected gradients on the nonnegative orthant

The projected gradient agrees with the gradient at positive coordinates
and retains only its negative part at zero coordinates. It vanishes
exactly at critical points. For steps within the coordinatewise clipping
thresholds, subtracting the scaled projected gradient agrees with
projecting an ordinary gradient step onto the orthant. The negative
projected gradient has strictly negative inner product with the gradient
whenever the projected gradient is nonzero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

@[expose] public section

noncomputable section

namespace NonnegativeOrthant

variable {n : ℕ}

/-- The projected gradient on the nonnegative orthant is the coordinatewise
clipped gradient vector associated to a feasible point `f`. -/
def projectedGradient
    (J : EuclideanSpace ℝ (Fin n) → ℝ) :
    dual_problem_feasible_set n → EuclideanSpace ℝ (Fin n) := fun ⟨f, _⟩ ↦
  WithLp.toLp 2
    (fun i ↦ if 0 < f i then gradient J f i else min (0 : ℝ) (gradient J f i))

/-- The `i`-th coordinate of `projectedGradient J ⟨f, hf⟩` is given by the
coordinatewise clipped gradient formula at the feasible point `f`. -/
theorem projectedGradient_apply
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n))
    (hf : f ∈ dual_problem_feasible_set n)
    (i : Fin n) :
    projectedGradient J ⟨f, hf⟩ i =
      if 0 < f i then gradient J f i else min (0 : ℝ) (gradient J f i) := by
  -- Unfold the definition and read off the `i`-th coordinate of `WithLp.toLp`.
  simp only [projectedGradient, PiLp.toLp_apply]

/-- At a strictly positive coordinate, `projectedGradient J ⟨f, hf⟩` agrees
with the ordinary gradient. -/
theorem projectedGradient_apply_of_pos
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n))
    (hf : f ∈ dual_problem_feasible_set n)
    (i : Fin n)
    (hi : 0 < f i) :
    projectedGradient J ⟨f, hf⟩ i = gradient J f i := by
  -- Reduce to the coordinate formula and simplify the positive branch.
  simp [projectedGradient_apply, hi]

/-- At a vanishing coordinate, `projectedGradient J ⟨f, hf⟩` is the minimum of
`0` and the corresponding gradient entry. -/
theorem projectedGradient_apply_of_eq_zero
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n))
    (hf : f ∈ dual_problem_feasible_set n)
    (i : Fin n)
    (hi : f i = 0) :
    projectedGradient J ⟨f, hf⟩ i = min (0 : ℝ) (gradient J f i) := by
  -- Rewrite the coordinate to zero so the clipped branch becomes the minimum.
  simp [projectedGradient_apply, hi]

/-- A feasible point `f` of the nonnegative orthant is a critical point of `J`
if and only if its projected gradient vanishes. -/
theorem isCriticalPoint_iff_projectedGradient_eq_zero
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : dual_problem_feasible_set n) :
    IsCriticalPoint J f ↔ projectedGradient J f = 0 := by
  have hf : ∀ i : Fin n, 0 ≤ (f : EuclideanSpace ℝ (Fin n)) i := by
    exact mem_dual_problem_feasible_set.mp f.property
  constructor
  · intro hcrit
    ext i
    by_cases hpos : 0 < (f : EuclideanSpace ℝ (Fin n)) i
    · rw [projectedGradient_apply_of_pos J (f : EuclideanSpace ℝ (Fin n)) f.property i hpos]
      exact (mul_eq_zero.mp (hcrit.complementarity i)).resolve_left (ne_of_gt hpos)
    · have hi : (f : EuclideanSpace ℝ (Fin n)) i = 0 := le_antisymm (le_of_not_gt hpos) (hf i)
      rw [projectedGradient_apply_of_eq_zero J (f : EuclideanSpace ℝ (Fin n)) f.property i hi]
      exact min_eq_left (hcrit.gradientNonneg i)
  · intro hproj
    refine (isCriticalPoint_iff J f).2 ?_
    refine ⟨f.property, ?_, ?_⟩
    · intro i
      by_cases hpos : 0 < (f : EuclideanSpace ℝ (Fin n)) i
      · have hgrad : gradient J f i = 0 := by
          have hcoord : projectedGradient J f i = 0 := by
            simpa using congrArg (fun g ↦ g i) hproj
          rw [projectedGradient_apply_of_pos J
            (f : EuclideanSpace ℝ (Fin n)) f.property i hpos] at hcoord
          exact hcoord
        simp [hgrad]
      · have hi : (f : EuclideanSpace ℝ (Fin n)) i = 0 := le_antisymm (le_of_not_gt hpos) (hf i)
        have hcoord : min (0 : ℝ) (gradient J f i) = 0 := by
          have hpg : projectedGradient J f i = 0 := by
            simpa using congrArg (fun g ↦ g i) hproj
          rw [projectedGradient_apply_of_eq_zero J
            (f : EuclideanSpace ℝ (Fin n)) f.property i hi] at hpg
          exact hpg
        exact min_eq_left_iff.mp hcoord
    · intro i
      by_cases hpos : 0 < (f : EuclideanSpace ℝ (Fin n)) i
      · have hgrad : gradient J f i = 0 := by
          have hcoord : projectedGradient J f i = 0 := by
            simpa using congrArg (fun g ↦ g i) hproj
          rw [projectedGradient_apply_of_pos J
            (f : EuclideanSpace ℝ (Fin n)) f.property i hpos] at hcoord
          exact hcoord
        simp [hgrad]
      · have hi : (f : EuclideanSpace ℝ (Fin n)) i = 0 := le_antisymm (le_of_not_gt hpos) (hf i)
        simp [hi]

/-- At a feasible point, a nonnegative step no larger than the clipping threshold
of each positive coordinate with positive gradient agrees after projection
with subtracting that step times the projected gradient. -/
theorem projector_sub_smul_gradient_eq_of_coordThreshold
    (n : ℕ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ dual_problem_feasible_set n)
    {α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hthreshold :
      ∀ i : Fin n, 0 < f i → 0 < gradient J f i → α ≤ f i / gradient J f i) :
    NonnegativeOrthant.projector n (f - α • gradient J f) =
      f - α • NonnegativeOrthant.projectedGradient J ⟨f, hf⟩ := by
  ext i
  change
      (NonnegativeOrthant.projector n (f - α • gradient J f)) i =
        (f - α • NonnegativeOrthant.projectedGradient J ⟨f, hf⟩) i
  -- Compare both sides coordinatewise through the explicit orthant clipping formula.
  rw [NonnegativeOrthant.projector_apply_eq_max]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hfi_pos : 0 < f i
  · by_cases hgrad_pos : 0 < gradient J f i
    · have hmul : α * gradient J f i ≤ f i := by
        exact (le_div_iff₀ hgrad_pos).mp (hthreshold i hfi_pos hgrad_pos)
      have hsub_nonneg : 0 ≤ f i - α * gradient J f i := sub_nonneg.mpr hmul
      -- Positive coordinates with positive gradient stay above the clipping boundary.
      rw [max_eq_left hsub_nonneg,
        NonnegativeOrthant.projectedGradient_apply_of_pos J f hf i hfi_pos]
    · have hmul_nonpos : α * gradient J f i ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos hα_nonneg (le_of_not_gt hgrad_pos)
      have hsub_nonneg : 0 ≤ f i - α * gradient J f i := by
        have hfi_nonneg : 0 ≤ f i := le_of_lt hfi_pos
        linarith
      -- If the gradient is nonpositive, the projected step still stays on the positive branch.
      rw [max_eq_left hsub_nonneg,
        NonnegativeOrthant.projectedGradient_apply_of_pos J f hf i hfi_pos]
  · have hfi_eq_zero : f i = 0 := by
      exact
        le_antisymm
          (le_of_not_gt hfi_pos)
          ((mem_dual_problem_feasible_set.mp hf) i)
    by_cases hgrad_pos : 0 < gradient J f i
    · have hterm_nonpos : f i - α * gradient J f i ≤ 0 := by
        rw [hfi_eq_zero]
        have hmul_nonneg : 0 ≤ α * gradient J f i := mul_nonneg hα_nonneg hgrad_pos.le
        linarith
      have hterm_nonpos' : 0 - α * gradient J f i ≤ 0 := by
        simpa [hfi_eq_zero] using hterm_nonpos
      -- A zero coordinate with positive gradient is clipped back to zero.
      rw [hfi_eq_zero]
      rw [NonnegativeOrthant.projectedGradient_apply_of_eq_zero J f hf i hfi_eq_zero]
      rw [min_eq_left hgrad_pos.le]
      rw [max_eq_right hterm_nonpos']
      simp
    · have hgrad_nonpos : gradient J f i ≤ 0 := le_of_not_gt hgrad_pos
      have hterm_nonneg : 0 ≤ f i - α * gradient J f i := by
        rw [hfi_eq_zero]
        have hmul_nonpos : α * gradient J f i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hα_nonneg hgrad_nonpos
        linarith
      have hterm_nonneg' : 0 ≤ 0 - α * gradient J f i := by
        simpa [hfi_eq_zero] using hterm_nonneg
      -- A zero coordinate with nonpositive gradient follows the clipped gradient formula.
      rw [hfi_eq_zero]
      rw [NonnegativeOrthant.projectedGradient_apply_of_eq_zero J f hf i hfi_eq_zero]
      rw [min_eq_right hgrad_nonpos]
      rw [max_eq_left hterm_nonneg']

/-- At a feasible point, the squared norm of the clipped gradient is at most
its inner product with the ordinary gradient. -/
theorem sqNorm_projectedGradient_le_inner
    (n : ℕ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ dual_problem_feasible_set n) :
    ‖NonnegativeOrthant.projectedGradient J ⟨f, hf⟩‖ ^ 2 ≤
      inner ℝ (gradient J f) (NonnegativeOrthant.projectedGradient J ⟨f, hf⟩) := by
  let pg := NonnegativeOrthant.projectedGradient J ⟨f, hf⟩
  have hcoord :
      ∀ i : Fin n,
        gradient J f i * pg i = pg i * pg i := by
    intro i
    by_cases hfi_pos : 0 < f i
    · -- Positive feasible coordinates keep the full gradient, so the product is a square.
      rw [NonnegativeOrthant.projectedGradient_apply_of_pos J f hf i hfi_pos]
    · have hfi_eq_zero : f i = 0 := by
        exact
          le_antisymm
            (le_of_not_gt hfi_pos)
            ((mem_dual_problem_feasible_set.mp hf) i)
      by_cases hgrad_pos : 0 < gradient J f i
      · -- Positive active-coordinate gradients are clipped to zero.
        rw [NonnegativeOrthant.projectedGradient_apply_of_eq_zero J f hf i hfi_eq_zero]
        rw [min_eq_left hgrad_pos.le]
        simp
      · have hgrad_nonpos : gradient J f i ≤ 0 := le_of_not_gt hgrad_pos
        -- Nonpositive active-coordinate gradients again contribute a square.
        rw [NonnegativeOrthant.projectedGradient_apply_of_eq_zero J f hf i hfi_eq_zero]
        rw [min_eq_right hgrad_nonpos]
  have hinner_eq :
      inner ℝ (gradient J f) pg = inner ℝ pg pg := by
    -- Expand both Euclidean inner products into the coordinate sum and compare summands.
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simpa [mul_comm] using hcoord i
  -- The real self-inner-product of `pg` is its squared norm.
  rw [hinner_eq]
  exact le_of_eq (real_inner_self_eq_norm_sq _).symm

/-- At a feasible point with nonzero projected gradient, its negative has
strictly negative inner product with the ordinary gradient. -/
theorem inner_gradient_neg_of_projectedGradient_ne_zero
    (n : ℕ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ dual_problem_feasible_set n)
    (hpg :
      NonnegativeOrthant.projectedGradient J ⟨f, hf⟩ ≠ 0) :
    inner ℝ (gradient J f) (-NonnegativeOrthant.projectedGradient J ⟨f, hf⟩) < 0 := by
  have hnorm : 0 < ‖projectedGradient J ⟨f, hf⟩‖ := norm_pos_iff.mpr hpg
  have hsq : 0 < ‖projectedGradient J ⟨f, hf⟩‖ ^ 2 := pow_pos hnorm _
  rw [inner_neg_right]
  exact neg_neg_of_pos (lt_of_lt_of_le hsq (sqNorm_projectedGradient_le_inner n J hf))

end NonnegativeOrthant
