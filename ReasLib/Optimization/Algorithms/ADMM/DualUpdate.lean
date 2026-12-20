/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Optimization.Duality.ADMM
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Analysis.Convex.Subdifferential.Quadratic
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Analysis.Convex.FiniteDomain

/-!
# The proximal dual update for ADMM

The dual update minimizes the negative dual objective plus a positive
quadratic penalty centered at the current multiplier. The module
expresses this objective using the two Fenchel conjugates and the
linear constraint term. Under interior finite-domain conditions on the
conjugates, a candidate is an update exactly when zero belongs to the
sum of the transported conjugate subdifferentials and the gradient of
the linear and quadratic terms.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommGroup X] [Module ℝ X]
variable [AddCommGroup Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]



/-- The ADMM dual update objective combines the dual objective with a positive quadratic tether centered at `yᵏ`. -/
def admm_dual_update_objective
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) : Y → EReal :=
  fun y ↦
    -admm_dual_objective_primal h₁ h₂ A B c y +
      ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal)

/-- Evaluating the ADMM dual update objective exposes the dual term and the quadratic tether centered at `yᵏ`. -/
@[simp] theorem admm_dual_update_objective_apply
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk y : Y) :
    admm_dual_update_objective ρ h₁ h₂ A B c yk y =
      -admm_dual_objective_primal h₁ h₂ A B c y +
        ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
  rfl

/-- The ADMM dual update set consists of the global minimizers of the dual objective with a
quadratic tether centered at `yᵏ`. -/
abbrev admm_dual_update
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) : Set Y :=
  unconstrained_problem_solutions (admm_dual_update_objective ρ h₁ h₂ A B c yk)

/-- A point `yᵏ⁺¹` belongs to the ADMM dual update set exactly when it globally minimizes the
canonical ADMM dual-update objective. -/
@[simp] theorem mem_admm_dual_update_iff
    {ρ : PosReal}
    {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c yk yNext : Y} :
    yNext ∈ admm_dual_update ρ h₁ h₂ A B c yk ↔
      IsMinOn (admm_dual_update_objective ρ h₁ h₂ A B c yk) Set.univ yNext := by
  rw [admm_dual_update]
  exact mem_unconstrained_problem_solutions_iff

end

section

variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The dual update objective has an explicit conjugate formula at points where both conjugate terms avoid `⊥`. -/
theorem admm_dual_update_objective_apply_eq_source_formula
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk y : Y)
    (h₁_ne_bot : (conjugate_function_primal h₁) (-A.adjoint y) ≠ ⊥)
    (h₂_ne_bot : (conjugate_function_primal h₂) (-B.adjoint y) ≠ ⊥) :
    admm_dual_update_objective ρ h₁ h₂ A B c yk y =
      (conjugate_function_primal h₁) (-A.adjoint y) +
        (conjugate_function_primal h₂) (-B.adjoint y) +
          ((inner ℝ c y : ℝ) : EReal) +
            ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- Rewrite the dual owner to the source formula first, then append the finite quadratic tether.
  rw [admm_dual_update_objective]
  rw [← admm_dual_minimization_view_primal_apply_of_nonbot h₁ h₂ A B c y h₁_ne_bot h₂_ne_bot]

/-- The dual update objective has an explicit conjugate formula whenever both conjugate terms avoid `⊥` at every point. -/
theorem admm_dual_update_objective_eq_source_formula
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y)
    (h₁_ne_bot : ∀ y, (conjugate_function_primal h₁) (-A.adjoint y) ≠ ⊥)
    (h₂_ne_bot : ∀ y, (conjugate_function_primal h₂) (-B.adjoint y) ≠ ⊥) :
    admm_dual_update_objective ρ h₁ h₂ A B c yk =
      fun y ↦
        (conjugate_function_primal h₁) (-A.adjoint y) +
          (conjugate_function_primal h₂) (-B.adjoint y) +
              ((inner ℝ c y : ℝ) : EReal) +
                ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  funext y
  exact admm_dual_update_objective_apply_eq_source_formula ρ h₁ h₂ A B c yk y
    (h₁_ne_bot y) (h₂_ne_bot y)

/-- A point `yᵏ⁺¹` belongs to the ADMM dual update set exactly when it globally minimizes the
explicit conjugate formula, provided the conjugate terms avoid `⊥` globally. -/
theorem mem_admm_dual_update_iff_source_formula
    {ρ : PosReal}
    {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c yk yNext : Y}
    (h₁_ne_bot : ∀ y, (conjugate_function_primal h₁) (-A.adjoint y) ≠ ⊥)
    (h₂_ne_bot : ∀ y, (conjugate_function_primal h₂) (-B.adjoint y) ≠ ⊥) :
    yNext ∈ admm_dual_update ρ h₁ h₂ A B c yk ↔
      IsMinOn
        (fun y ↦
          (conjugate_function_primal h₁) (-A.adjoint y) +
          (conjugate_function_primal h₂) (-B.adjoint y) +
              ((inner ℝ c y : ℝ) : EReal) +
                ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal))
        Set.univ yNext := by
  rw [mem_admm_dual_update_iff,
    admm_dual_update_objective_eq_source_formula ρ h₁ h₂ A B c yk h₁_ne_bot h₂_ne_bot]

end

section

open InnerProductSpace (toDualMap)
open scoped Pointwise

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At a point where both conjugate-affine terms lie in the interiors of their finite domains, the
Euclidean subdifferential of the canonical ADMM dual-update objective splits as the sum of the two
transported conjugate subdifferentials and the singleton contributed by the linear-plus-quadratic
tether. -/
theorem euclideanSubdifferential_admm_dual_update_objective_eq
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk y : Y)
    (hy₁ : -A.adjoint y ∈ interior (finite_domain (conjugate_function_primal h₁)))
    (hy₂ : -B.adjoint y ∈ interior (finite_domain (conjugate_function_primal h₂))) :
    euclideanSubdifferential (admm_dual_update_objective ρ h₁ h₂ A B c yk) y =
      (-A) '' euclideanSubdifferential (conjugate_function_primal h₁) (-A.adjoint y) +
        (-B) '' euclideanSubdifferential (conjugate_function_primal h₂) (-B.adjoint y) +
          {c + (1 / (ρ : ℝ)) • (y - yk)} := by
  let f₁ : Y → EReal := fun y' ↦ (conjugate_function_primal h₁) (-A.adjoint y')
  let f₂ : Y → EReal := fun y' ↦ (conjugate_function_primal h₂) (-B.adjoint y')
  let f₃ : Y → EReal := fun y' ↦
    ((inner ℝ c y' : ℝ) : EReal) +
      ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y' - yk‖ ^ (2 : ℕ)) : ℝ) : EReal)
  have h₁_convex : is_convex_function (conjugate_function_primal h₁) :=
    (conjugate_function_closed_and_convex h₁).2
  have h₂_convex : is_convex_function (conjugate_function_primal h₂) :=
    (conjugate_function_closed_and_convex h₂).2
  have h₁_ne_bot : ∀ x : X, (conjugate_function_primal h₁) x ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain (conjugate_function_primal h₁) _ h₁_convex hy₁
  have h₂_ne_bot : ∀ z : Z, (conjugate_function_primal h₂) z ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain (conjugate_function_primal h₂) _ h₂_convex hy₂
  have hsource :
      admm_dual_update_objective ρ h₁ h₂ A B c yk = f₁ + f₂ + f₃ := by
    have hformula := admm_dual_update_objective_eq_source_formula ρ h₁ h₂ A B c yk
      (fun y' ↦ h₁_ne_bot (-A.adjoint y')) (fun y' ↦ h₂_ne_bot (-B.adjoint y'))
    funext y'
    simpa only [f₁, f₂, f₃, Pi.add_apply, add_assoc] using
      congrArg (fun F : Y → EReal ↦ F y') hformula
  rw [hsource]
  have hf₁_convex : is_convex_function f₁ := by
    simpa [f₁, Function.comp] using
      (is_convex_function_precompose_affineMap h₁_convex ((-A.adjoint).toAffineMap))
  have hf₂_convex : is_convex_function f₂ := by
    simpa [f₂, Function.comp] using
      (is_convex_function_precompose_affineMap h₂_convex ((-B.adjoint).toAffineMap))
  have hf₃_fd : finite_domain f₃ = Set.univ :=
    finite_domain_linear_quadratic_tether_eq_univ ρ c yk
  have hf₃_convex : is_convex_function f₃ := by
    have hf₃_eff : effective_domain f₃ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact (show x ∈ finite_domain f₃ by simp [hf₃_fd]).1
    refine is_convex_function_of_subdifferentiable_on_convex_effective_domain
      (by rw [hf₃_eff]; exact convex_univ) ?_
    intro x _
    apply mem_subdifferential_domain.mpr
    have hx_mem : c + (1 / (ρ : ℝ)) • (x - yk) ∈ euclideanSubdifferential f₃ x := by
      change _ ∈ euclideanSubdifferential
        (fun y' : Y ↦ ((inner ℝ c y' : ℝ) : EReal) +
          (((1 / (2 * (ρ : ℝ))) * ‖y' - yk‖ ^ (2 : ℕ) : ℝ) : EReal)) x
      rw [euclideanSubdifferential_linear_quadratic_tether_eq_singleton]
      exact Set.mem_singleton _
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hx_mem
    exact ⟨_, hx_mem⟩
  have hf₁_int : y ∈ interior (finite_domain f₁) :=
    mem_interior_finiteDomain_precompose_affineMap _ (-A.adjoint).toAffineMap y hy₁
  have hf₂_int : y ∈ interior (finite_domain f₂) :=
    mem_interior_finiteDomain_precompose_affineMap _ (-B.adjoint).toAffineMap y hy₂
  have hf₃_int : y ∈ interior (finite_domain f₃) := by
    simp [hf₃_fd]
  have hsum12 :
      euclideanSubdifferential (f₁ + f₂) y =
        euclideanSubdifferential f₁ y + euclideanSubdifferential f₂ y := by
    exact euclideanSubdifferential_add_eq_sum_of_mem_interiors
      f₁ f₂ y hf₁_convex hf₂_convex hf₁_int hf₂_int
  have hsum123 :
      euclideanSubdifferential (f₁ + f₂ + f₃) y =
        euclideanSubdifferential (f₁ + f₂) y + euclideanSubdifferential f₃ y := by
    have hf₁_ne_bot : ∀ y' : Y, f₁ y' ≠ ⊥ := by
      intro y'
      simpa [f₁] using h₁_ne_bot (-A.adjoint y')
    have hf₂_ne_bot : ∀ y' : Y, f₂ y' ≠ ⊥ := by
      intro y'
      simpa [f₂] using h₂_ne_bot (-B.adjoint y')
    exact euclideanSubdifferential_add_eq_sum_of_mem_interiors
      (f₁ + f₂) f₃ y
      (is_convex_function_pointwise_add hf₁_convex hf₂_convex hf₁_ne_bot hf₂_ne_bot)
      hf₃_convex
      (mem_interior_finite_domain_add_of_mem_interiors f₁ f₂ hf₁_int hf₂_int)
      hf₃_int
  calc
    euclideanSubdifferential (f₁ + f₂ + f₃) y =
        euclideanSubdifferential (f₁ + f₂) y + euclideanSubdifferential f₃ y := hsum123
    _ =
        (euclideanSubdifferential f₁ y + euclideanSubdifferential f₂ y) +
          euclideanSubdifferential f₃ y := by rw [hsum12]
    _ =
        ((-A) '' euclideanSubdifferential (conjugate_function_primal h₁) (-A.adjoint y) +
            (-B) '' euclideanSubdifferential (conjugate_function_primal h₂) (-B.adjoint y)) +
          {c + (1 / (ρ : ℝ)) • (y - yk)} := by
            rw [euclideanSubdifferential_precompose_neg_adjoint_eq_image
                (f := (conjugate_function_primal h₁)) (L := A) (y := y) h₁_convex hy₁,
              euclideanSubdifferential_precompose_neg_adjoint_eq_image
                (f := (conjugate_function_primal h₂)) (L := B) (y := y) h₂_convex hy₂,
              euclideanSubdifferential_linear_quadratic_tether_eq_singleton (ρ := ρ) c yk y]

/-- Under the two interior finite-domain qualifications on the conjugates, a point belongs
to the ADMM dual update set exactly when the sum of the two transported conjugate
subdifferentials and the linear-plus-quadratic tether subdifferential contains zero. -/
theorem mem_admm_dual_update_iff_zero_mem_split_subdifferential_sum
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk yNext : Y)
    (hy₁ : -A.adjoint yNext ∈ interior (finite_domain (conjugate_function_primal h₁)))
    (hy₂ : -B.adjoint yNext ∈ interior (finite_domain (conjugate_function_primal h₂))) :
    yNext ∈ admm_dual_update ρ h₁ h₂ A B c yk ↔
      0 ∈ (-A) '' euclideanSubdifferential (conjugate_function_primal h₁) (-A.adjoint yNext) +
        (-B) '' euclideanSubdifferential (conjugate_function_primal h₂) (-B.adjoint yNext) +
          {c + (1 / (ρ : ℝ)) • (yNext - yk)} := by
  have hy₁_fd : -A.adjoint yNext ∈ finite_domain (conjugate_function_primal h₁) :=
    interior_subset hy₁
  have hy₂_fd : -B.adjoint yNext ∈ finite_domain (conjugate_function_primal h₂) :=
    interior_subset hy₂
  rcases hy₁_fd with ⟨hy₁_top, hy₁_bot⟩
  rcases hy₂_fd with ⟨hy₂_top, hy₂_bot⟩
  have hdom :
      (effective_domain (admm_dual_update_objective ρ h₁ h₂ A B c yk)).Nonempty := by
    refine ⟨yNext, ?_⟩
    change admm_dual_update_objective ρ h₁ h₂ A B c yk yNext < ⊤
    rw [admm_dual_update_objective_apply_eq_source_formula ρ h₁ h₂ A B c yk yNext hy₁_bot hy₂_bot]
    apply EReal.add_lt_top
    · exact EReal.add_ne_top (EReal.add_ne_top (ne_of_lt hy₁_top) (ne_of_lt hy₂_top))
        (EReal.coe_ne_top _)
    · exact EReal.coe_ne_top _
  rw [mem_admm_dual_update_iff]
  rw [isMinOn_univ_iff_zero_mem_subdifferential (f := admm_dual_update_objective ρ h₁ h₂ A B c yk)
    hdom]
  rw [← zero_mem_euclideanSubdifferential_iff_zero_mem_subdifferential,
    euclideanSubdifferential_admm_dual_update_objective_eq ρ h₁ h₂ A B c yk yNext hy₁ hy₂]

end

end
