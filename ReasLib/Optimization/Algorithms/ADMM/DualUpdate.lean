module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Optimization.Duality.ADMM
public import ReasLib.Order.Minimizer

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
end
