/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Order.Minimizer
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Dual optimality for the two-block ADMM problem

The two block subproblems add affine terms obtained by applying the constraint
adjoints to the multiplier. By Fenchel–Young equality, minimizing one of these
subproblems is equivalent to the canonical double-dual image of the minimizer
belonging to the corresponding conjugate subdifferential. The dual optimality
condition is thus equivalent to finding both block minimizers at the next
multiplier with the prescribed residual update.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

open InnerProductSpace (toDualMap)

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]



/-- The ADMM subproblem for one block, with the affine perturbation determined
by the adjoint of its constraint map and the current multiplier. -/
def admm_subproblem (h : X → EReal) (A : X →ₗ[ℝ] Y) (y : Y) : X → EReal :=
  fun x ↦ ((inner ℝ (A.adjoint y) x : ℝ) : EReal) + h x

/-- The value of the perturbed objective at a point of the block. -/
@[simp] theorem admm_subproblem_apply
    (h : X → EReal) (A : X →ₗ[ℝ] Y) (y : Y) (x : X) :
    admm_subproblem h A y x = ((inner ℝ (A.adjoint y) x : ℝ) : EReal) + h x := rfl

/-- The dual optimality predicate asserts the existence of primal witnesses whose
canonical double-dual images lie in the subdifferentials of `h₁^*` and `h₂^*` at
`-Aᵀ yNext` and `-Bᵀ yNext`, and whose values realize the affine dual update. -/
def admm_dual_optimality_condition
    (ρ : ℝ)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk yNext : Y) : Prop :=
  ∃ xNext,
    Module.Dual.eval ℝ X xNext ∈
        ∂ (conjugate_function h₁)(toDualMap ℝ X (-A.adjoint yNext)) ∧
      ∃ zNext,
        Module.Dual.eval ℝ Z zNext ∈
            ∂ (conjugate_function h₂)(toDualMap ℝ Z (-B.adjoint yNext)) ∧
          yNext = yk + ρ • (A xNext + B zNext - c)

/-- on the whole space, maximizing `φ` is equivalent to minimizing
its pointwise negation. -/
lemma isMaxOn_univ_iff_isMinOn_univ_neg
    (φ : X → EReal) (x : X) :
    IsMaxOn φ Set.univ x ↔ IsMinOn (fun x' ↦ -φ x') Set.univ x := by
  -- Unfold both extremality predicates on `Set.univ` and compare them pointwise by negation.
  rw [isMaxOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hx u
    exact EReal.neg_le_neg_iff.2 (hx u)
  · intro hx u
    exact EReal.neg_le_neg_iff.1 (hx u)

/-- Negating the affine functional minus the block objective gives the ADMM subproblem. -/
lemma neg_pairing_sub_eq_admm_subproblem
    (h : X → EReal) (A : X →ₗ[ℝ] Y)
    (hh_proper : IsProperExtendedRealFunction h)
    (y : Y) :
    (fun x' : X ↦ -(((toDualMap ℝ X (-A.adjoint y)) x' : EReal) - h x')) =
      admm_subproblem h A y := by
  funext x'
  -- Negate the affine-minus-`h` expression using properness to exclude the `-∞` case.
  have hneg :
      -(((toDualMap ℝ X (-A.adjoint y)) x' : EReal) - h x') =
        -((toDualMap ℝ X (-A.adjoint y)) x' : EReal) + h x' := by
    rw [EReal.neg_sub] <;> simp [hh_proper.ne_bot x']
  -- Then identify the resulting affine term with `⟪Aᵀ y, x'⟫ + h(x')`.
  rw [hneg, admm_subproblem_apply]
  simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]

/-- The canonical double-dual image of a point belongs to the conjugate
subdifferential at the negative adjoint multiplier exactly when the point
minimizes this block's ADMM objective. -/
theorem eval_mem_conjugate_subdifferential_iff_mem_admm_subproblem_solutions
    (h : X → EReal) (A : X →ₗ[ℝ] Y)
    (hh_proper : IsProperExtendedRealFunction h)
    (hh_closed : LowerSemicontinuous h) (hh_convex : is_convex_function h)
    (y : Y) (x : X) :
    Module.Dual.eval ℝ X x ∈
        ∂ (conjugate_function h)(toDualMap ℝ X (-A.adjoint y)) ↔
      x ∈ unconstrained_problem_solutions (admm_subproblem h A y) := by
  let ℓ : Module.Dual ℝ X := toDualMap ℝ X (-A.adjoint y)
  let φ : X → EReal := fun x' ↦ (ℓ x' : EReal) - h x'
  have hmax :
      Module.Dual.eval ℝ X x ∈ ∂ (conjugate_function h)(ℓ) ↔ IsMaxOn φ Set.univ x := by
    constructor
    · intro hx
      rw [subdifferential_conjugate_eq_eval_image_argmax_affine_minus
        h hh_proper hh_closed hh_convex ℓ] at hx
      rcases hx with ⟨x', hx', hEval⟩
      have hxEq : x' = x :=
        Module.eval_apply_injective ℝ hEval
      simpa [φ] using hxEq ▸ hx'
    · intro hx
      rw [subdifferential_conjugate_eq_eval_image_argmax_affine_minus
        h hh_proper hh_closed hh_convex ℓ]
      exact ⟨x, by simpa [φ] using hx, rfl⟩
  have hmin :
      IsMaxOn φ Set.univ x ↔ IsMinOn (admm_subproblem h A y) Set.univ x := by
    -- Replace the argmax viewpoint by the equivalent argmin viewpoint for the negated objective.
    have hobj : (fun x' : X ↦ -φ x') = admm_subproblem h A y := by
      simpa [φ, ℓ] using neg_pairing_sub_eq_admm_subproblem h A hh_proper y
    calc
      IsMaxOn φ Set.univ x ↔ IsMinOn (fun x' : X ↦ -φ x') Set.univ x := by
        simpa [φ] using isMaxOn_univ_iff_isMinOn_univ_neg φ x
      _ ↔ IsMinOn (admm_subproblem h A y) Set.univ x := by
        constructor
        · intro hxMin
          simpa [hobj] using hxMin
        · intro hxMin
          simpa [hobj] using hxMin
  have hsol :
      IsMinOn (admm_subproblem h A y) Set.univ x ↔
        x ∈ unconstrained_problem_solutions (admm_subproblem h A y) := by
    -- Translate the `IsMinOn` statement into membership in the canonical global solution set.
    simpa using
      (mem_unconstrained_problem_solutions_iff :
        x ∈ unconstrained_problem_solutions (admm_subproblem h A y) ↔
          IsMinOn (admm_subproblem h A y) Set.univ x).symm
  -- Chain the conjugate-subgradient, argmax, and argmin characterizations.
  have hchain :
      Module.Dual.eval ℝ X x ∈ ∂ (conjugate_function h)(ℓ) ↔
        x ∈ unconstrained_problem_solutions (admm_subproblem h A y) :=
    hmax.trans (hmin.trans hsol)
  simpa [ℓ] using hchain

/-- The dual optimality predicate is equivalent to the existence of minimizers of
the two affine subproblems `x ↦ ⟪Aᵀ yNext, x⟫ + h₁(x)` and
`z ↦ ⟪Bᵀ yNext, z⟫ + h₂(z)` that satisfy the affine update
`yNext = yk + ρ • (A xNext + B zNext - c)`. -/
theorem admm_dual_optimality_iff_argmin_update
    (ρ : ℝ)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk yNext : Y)
    (hPair : IsADMMConvexObjectivePair h₁ h₂) :
    admm_dual_optimality_condition ρ h₁ h₂ A B c yk yNext ↔
      ∃ xNext ∈ unconstrained_problem_solutions (admm_subproblem h₁ A yNext),
        ∃ zNext ∈ unconstrained_problem_solutions (admm_subproblem h₂ B yNext),
          yNext = yk + ρ • (A xNext + B zNext - c) := by
  constructor
  · intro h
    -- Unpack equation (15.5) and convert each conjugate-subgradient clause into an argmin clause.
    rcases h with ⟨xNext, hxNext, zNext, hzNext, hyNext⟩
    have hxMin :
        xNext ∈ unconstrained_problem_solutions (admm_subproblem h₁ A yNext) :=
      (eval_mem_conjugate_subdifferential_iff_mem_admm_subproblem_solutions
        h₁ A hPair.toIsProperExtendedRealFunction hPair.h₁_closed hPair.h₁_convex
        yNext xNext).1 hxNext
    have hzMin :
        zNext ∈ unconstrained_problem_solutions (admm_subproblem h₂ B yNext) :=
      (eval_mem_conjugate_subdifferential_iff_mem_admm_subproblem_solutions
        h₂ B hPair.h₂_proper hPair.h₂_closed hPair.h₂_convex
        yNext zNext).1 hzNext
    exact ⟨xNext, hxMin, zNext, hzMin, hyNext⟩
  · intro h
    -- Repackage the primal argmin witnesses as the conjugate-subgradient witnesses of (15.5).
    rcases h with ⟨xNext, hxMin, zNext, hzMin, hyNext⟩
    have hxNext :
        Module.Dual.eval ℝ X xNext ∈
          ∂ (conjugate_function h₁)(toDualMap ℝ X (-A.adjoint yNext)) :=
      (eval_mem_conjugate_subdifferential_iff_mem_admm_subproblem_solutions
        h₁ A hPair.toIsProperExtendedRealFunction hPair.h₁_closed hPair.h₁_convex
        yNext xNext).2 hxMin
    have hzNext :
        Module.Dual.eval ℝ Z zNext ∈
          ∂ (conjugate_function h₂)(toDualMap ℝ Z (-B.adjoint yNext)) :=
      (eval_mem_conjugate_subdifferential_iff_mem_admm_subproblem_solutions
        h₂ B hPair.h₂_proper hPair.h₂_closed hPair.h₂_convex
        yNext zNext).2 hzMin
    exact ⟨xNext, hxNext, zNext, hzNext, hyNext⟩

end
