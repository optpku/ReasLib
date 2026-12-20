/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Optimization.Problems.ADMM.Optimality
public import ReasLib.Analysis.Convex.Subdifferential.InnerProductAffine
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.Optimality

/-!
# Euclidean subgradient conditions for ADMM

Each linearly perturbed block objective is minimized exactly where the
negative adjoint image of the multiplier belongs to the block's Euclidean
subdifferential. For a proper convex objective pair, ADMM dual optimality
is equivalent to finding two such block points with the new multiplier
equal to the old multiplier plus the penalty-scaled affine residual.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

noncomputable section
universe u v w

namespace ADMM

public section

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A point minimizes the ADMM x-subproblem exactly when the negative adjoint multiplier
belongs to the Euclidean subdifferential of its objective at that point. -/
theorem mem_x_subproblem_iff
    (h₁ : X → EReal) (A : X →ₗ[ℝ] Y)
    (hh₁_dom : (effective_domain h₁).Nonempty)
    (y : Y) (x : X) :
    x ∈ unconstrained_problem_solutions (admm_x_subproblem h₁ A y) ↔
      -A.adjoint y ∈ euclideanSubdifferential h₁ x := by
  have hdom :
      (effective_domain (admm_x_subproblem h₁ A y)).Nonempty := by
    rcases hh₁_dom with ⟨x₀, hx₀⟩
    exact ⟨x₀, by
      simpa [admm_x_subproblem] using
        (InnerProductAffine.mem_domain_perturbation_iff h₁ (A.adjoint y) x₀).2 hx₀⟩
  rw [mem_unconstrained_problem_solutions_iff]
  exact (isMinOn_univ_iff_zero_mem_subdifferential hdom).trans <| by
    simpa [admm_x_subproblem] using!
      InnerProductAffine.zero_mem_perturbation_iff
        h₁ (A.adjoint y) x

end

section

variable {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A point minimizes the ADMM z-subproblem exactly when the negative adjoint multiplier
belongs to the Euclidean subdifferential of its objective at that point. -/
theorem mem_z_subproblem_iff
    (h₂ : Z → EReal) (B : Z →ₗ[ℝ] Y)
    (hh₂_dom : (effective_domain h₂).Nonempty)
    (y : Y) (z : Z) :
    z ∈ unconstrained_problem_solutions (admm_z_subproblem h₂ B y) ↔
      -B.adjoint y ∈ euclideanSubdifferential h₂ z := by
  have hdom :
      (effective_domain (admm_z_subproblem h₂ B y)).Nonempty := by
    rcases hh₂_dom with ⟨z₀, hz₀⟩
    exact ⟨z₀, by
      simpa [admm_z_subproblem] using
        (InnerProductAffine.mem_domain_perturbation_iff h₂ (B.adjoint y) z₀).2 hz₀⟩
  rw [mem_unconstrained_problem_solutions_iff]
  exact (isMinOn_univ_iff_zero_mem_subdifferential hdom).trans <| by
    simpa [admm_z_subproblem] using!
      InnerProductAffine.zero_mem_perturbation_iff
        h₂ (B.adjoint y) z

end

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- ADMM dual optimality is equivalent to the existence of primal points satisfying the
corresponding Euclidean subdifferential conditions and affine multiplier update. -/
theorem dual_optimality_iff_subgradient_update
    (ρ : ℝ)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk yNext : Y)
    (hPair : IsADMMConvexObjectivePair h₁ h₂) :
    admm_dual_optimality_condition ρ h₁ h₂ A B c yk yNext ↔
      ∃ xNext,
        -A.adjoint yNext ∈ euclideanSubdifferential h₁ xNext ∧
          ∃ zNext,
            -B.adjoint yNext ∈ euclideanSubdifferential h₂ zNext ∧
              yNext = yk + ρ • (A xNext + B zNext - c) := by
  constructor
  · intro hdual
    rcases
        (admm_dual_optimality_iff_argmin_update
          ρ h₁ h₂ A B c yk yNext hPair).1 hdual with
      ⟨xNext, hxMin, zNext, hzMin, hyNext⟩
    refine ⟨xNext, ?_, zNext, ?_, hyNext⟩
    · exact
        (mem_x_subproblem_iff
          h₁ A hPair.toIsProperExtendedRealFunction.effective_domain_nonempty yNext xNext).1 hxMin
    · exact
        (mem_z_subproblem_iff
          h₂ B hPair.h₂_proper.effective_domain_nonempty yNext zNext).1 hzMin
  · rintro ⟨xNext, hxNext, zNext, hzNext, hyNext⟩
    refine
      (admm_dual_optimality_iff_argmin_update
        ρ h₁ h₂ A B c yk yNext hPair).2 ?_
    refine ⟨xNext, ?_, zNext, ?_, hyNext⟩
    · exact
        (mem_x_subproblem_iff
          h₁ A hPair.toIsProperExtendedRealFunction.effective_domain_nonempty yNext xNext).2 hxNext
    · exact
        (mem_z_subproblem_iff
          h₂ B hPair.h₂_proper.effective_domain_nonempty yNext zNext).2 hzNext


end

end

end ADMM
