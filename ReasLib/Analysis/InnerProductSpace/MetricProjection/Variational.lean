/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variational characterization of projected steps

Let `xStar` belong to a complete convex subset of a real inner product space.
Taking a positive step from `xStar` in direction `-g` and projecting back returns
`xStar` exactly when every feasible displacement from `xStar` has nonnegative
inner product with `g`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 11.
-/

@[expose] public section

noncomputable section

/-- A positive step opposite a direction projects back to a feasible point exactly when all
feasible displacements have nonnegative pairing with that direction. -/
theorem nearestPointProjection_sub_smul_eq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (hC : IsComplete C) (hconv : Convex ℝ C) (xStar : E)
    (hxStar : xStar ∈ C) (g : E) {α : ℝ} (hα : 0 < α) :
    nearestPointProjection C ⟨xStar, hxStar⟩ hC hconv (xStar - α • g) = xStar ↔
      ∀ x ∈ C, 0 ≤ inner ℝ (x - xStar) g := by
  constructor
  · intro hProjection x hx
    have hprojection_le :
        inner ℝ
            ((xStar - α • g) -
              nearestPointProjection
                C ⟨xStar, hxStar⟩ hC hconv
                (xStar - α • g))
            (x - nearestPointProjection
              C ⟨xStar, hxStar⟩ hC hconv
              (xStar - α • g)) ≤ 0 := by
      simpa using
        real_inner_sub_nearestPointProjection_le_zero
          C ⟨xStar, hxStar⟩ hC hconv
          (xStar - α • g)
          x
          hx
    have hscaled :
        -α * inner ℝ (x - xStar) g ≤ 0 := by
      have hsub : (xStar - α • g) - xStar = -α • g := by simp
      rw [hProjection, hsub] at hprojection_le
      simpa [inner_smul_left, real_inner_comm, mul_comm, mul_left_comm, mul_assoc] using
        hprojection_le
    have hpair : 0 ≤ inner ℝ (x - xStar) g := by
      nlinarith
    exact hpair
  · intro hpair
    let projection :=
      nearestPointProjection
        C ⟨xStar, hxStar⟩ hC hconv
        (xStar - α • g)
    have hprojection_mem : projection ∈ C := by
      exact
        nearestPointProjection_mem
          C ⟨xStar, hxStar⟩ hC hconv
          (xStar - α • g)
    have hprojection_le :
        inner ℝ ((xStar - α • g) - projection) (xStar - projection) ≤ 0 := by
      simpa [projection] using
        real_inner_sub_nearestPointProjection_le_zero
          C ⟨xStar, hxStar⟩ hC hconv
          (xStar - α • g)
          xStar
          hxStar
    have hpair_projection :
        0 ≤ inner ℝ (projection - xStar) g := hpair projection hprojection_mem
    have hpair_le :
        inner ℝ (xStar - projection) g ≤ 0 := by
      simpa [sub_eq_add_neg, inner_add_left, inner_add_right, inner_neg_left] using
        hpair_projection
    have hpair_le' :
        inner ℝ g (xStar - projection) ≤ 0 := by
      simpa [real_inner_comm] using hpair_le
    have hnorm_sq_le :
        ‖xStar - projection‖ ^ (2 : ℕ) ≤ 0 := by
      -- Combine the projection inequality with the nonnegative-pairing hypothesis at the
      -- projected point to force the norm square to vanish.
      have hmain :
          ‖xStar - projection‖ ^ (2 : ℕ) ≤ α * inner ℝ g (xStar - projection) := by
        have hsub :
            (xStar - α • g) - projection = (xStar - projection) - α • g := by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        rw [hsub] at hprojection_le
        simpa [inner_sub_left, inner_smul_left, real_inner_comm, mul_comm, mul_left_comm,
          mul_assoc, sq] using hprojection_le
      nlinarith [hmain, hpair_le', hα]
    have hnorm_sq_nonneg : 0 ≤ ‖xStar - projection‖ ^ (2 : ℕ) := by positivity
    have hnorm_sq_eq : ‖xStar - projection‖ ^ (2 : ℕ) = 0 :=
      le_antisymm hnorm_sq_le hnorm_sq_nonneg
    have hzero : xStar - projection = 0 := by
      have hnorm_zero : ‖xStar - projection‖ = 0 := by
        nlinarith [hnorm_sq_eq]
      exact norm_eq_zero.mp hnorm_zero
    exact (sub_eq_zero.mp hzero).symm
