/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Optimization.Problems.ADMM
public import ReasLib.Optimization.Duality.ADMM
public import ReasLib.Order.Minimizer

/-!
# Joint and alternating ADMM primal updates

For the constraint `A x + B z = c`, the joint primal update minimizes the
sum of the two extended-real objectives and a squared residual shifted by
the scaled multiplier. Completing the square relates this objective to the
augmented Lagrangian up to a constant depending only on the multiplier.

The alternating update minimizes first in `x` with the old `z` fixed, then
in `z` with the new `x` fixed. Both trajectory definitions update the
multiplier by adding the penalty parameter times the new constraint residual.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The shifted joint ADMM primal objective at multiplier iterate `yk`. -/
def admm_primal_update_objective
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) : X × Z → EReal :=
  fun xz ↦ admm_objective h₁ h₂ xz +
    ((((ρ : ℝ) / 2) * ‖A xz.1 + B xz.2 - c + (1 / (ρ : ℝ)) • yk‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- Evaluation of the shifted joint ADMM primal objective at a pair. -/
@[simp] theorem admm_primal_update_objective_apply
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) (x : X) (z : Z) :
    admm_primal_update_objective ρ h₁ h₂ A B c yk (x, z) =
      h₁ x + h₂ z +
        ((((ρ : ℝ) / 2) * ‖A x + B z - c + (1 / (ρ : ℝ)) • yk‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  simp [admm_primal_update_objective, admm_objective]

/-- The set of joint primal minimizers for the shifted ADMM objective. -/
abbrev admm_primal_update_argmin
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) : Set (X × Z) :=
  unconstrained_problem_solutions (admm_primal_update_objective ρ h₁ h₂ A B c yk)

/-- The joint ADMM primal update set unfolds to the unconstrained solution set. -/
theorem admm_primal_update_argmin_def
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) :
    admm_primal_update_argmin ρ h₁ h₂ A B c yk =
      unconstrained_problem_solutions (admm_primal_update_objective ρ h₁ h₂ A B c yk) := rfl

/-- Membership in the joint ADMM primal update set is global minimization. -/
@[simp] theorem mem_admm_primal_update_argmin_iff
    {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c yk : Y} {xNext : X} {zNext : Z} :
    (xNext, zNext) ∈ admm_primal_update_argmin ρ h₁ h₂ A B c yk ↔
      IsMinOn (admm_primal_update_objective ρ h₁ h₂ A B c yk) Set.univ (xNext, zNext) :=
  mem_unconstrained_problem_solutions_iff

end

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [AddCommGroup Y] [Module ℝ Y]

/-- The affine ADMM multiplier update. -/
def admm_multiplier_update
    (ρ : PosReal) (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y)
    (xNext : X) (zNext : Z) : Y := yk + (ρ : ℝ) • (A xNext + B zNext - c)

/-- Computation rule for the affine ADMM multiplier update. -/
@[simp] theorem admm_multiplier_update_eq
    (ρ : PosReal) (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y)
    (xNext : X) (zNext : Z) :
    admm_multiplier_update ρ A B c yk xNext zNext =
      yk + (ρ : ℝ) • (A xNext + B zNext - c) := rfl

end

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A sequence is an ADMM trajectory when it satisfies initialization, joint primal minimization,
and multiplier update laws at every iteration. -/
class IsADMMTrajectory
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y) (y0 : Y) : Prop where
  y_zero : y 0 = y0
  primal_step (k : ℕ) :
    (x (k + 1), z (k + 1)) ∈ admm_primal_update_argmin ρ h₁ h₂ A B c (y k)
  multiplier_step (k : ℕ) :
    y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1))

instance {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y} {y0 : Y} :
    Subsingleton (IsADMMTrajectory ρ h₁ h₂ A B c x z y y0) := inferInstance

/-- The initialization law of an ADMM trajectory. -/
theorem is_admm_trajectory_zero
    {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y} {y0 : Y}
    (h : IsADMMTrajectory ρ h₁ h₂ A B c x z y y0) : y 0 = y0 := h.y_zero

/-- The two step laws of an ADMM trajectory at one iteration. -/
theorem is_admm_trajectory_step
    {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y} {y0 : Y}
    (h : IsADMMTrajectory ρ h₁ h₂ A B c x z y y0) (k : ℕ) :
    (x (k + 1), z (k + 1)) ∈ admm_primal_update_argmin ρ h₁ h₂ A B c (y k) ∧
      y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1)) :=
  ⟨h.primal_step k, h.multiplier_step k⟩

end

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Completion of the square for the shifted ADMM penalty. -/
theorem admm_penalty_complete_square (ρ : PosReal) (r y : Y) :
    ((ρ : ℝ) / 2) * ‖r + (1 / (ρ : ℝ)) • y‖ ^ (2 : ℕ) =
      inner ℝ y r + ((ρ : ℝ) / 2) * ‖r‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ) / (2 * (ρ : ℝ)) := by
  have hρ : (ρ : ℝ) ≠ 0 := ne_of_gt ρ.2
  rw [norm_add_sq_real]
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ρ.2.le)]
  field_simp [hρ]
  rw [real_inner_comm]
  ring

/-- The shifted primal objective equals the augmented Lagrangian plus its multiplier constant. -/
theorem admm_primal_update_objective_eq_admm_augmented_lagrangian_add_constant
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk : Y) (x : X) (z : Z) :
    admm_primal_update_objective ρ h₁ h₂ A B c yk (x, z) =
      admm_augmented_lagrangian h₁ h₂ A B c (ρ : ℝ) x z yk +
        (((‖yk‖ ^ (2 : ℕ) / (2 * (ρ : ℝ)) : ℝ) : EReal)) := by
  let r : Y := A x + B z - c
  have hsquare := admm_penalty_complete_square ρ r yk
  simpa [admm_primal_update_objective_apply, admm_augmented_lagrangian_apply, r,
    add_assoc, add_left_comm, add_comm] using
    congrArg (fun t : ℝ ↦ h₁ x + h₂ z + (t : EReal)) hsquare

end

section
variable {X : Type u} {Z : Type v} {Y : Type w}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Z] [Module ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The ADMM x-subproblem objective obtained by freezing the z-variable in the joint primal update objective. -/
def admm_x_update_objective
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (zk : Z) (yk : Y) : X → EReal :=
  fun x ↦ admm_primal_update_objective ρ h₁ (0 : Z → EReal) A B c yk (x, zk)

/-- Evaluation of the ADMM x-subproblem objective at a point. -/
@[simp] theorem admm_x_update_objective_apply
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (zk : Z) (yk : Y) (x : X) :
    admm_x_update_objective ρ h₁ A B c zk yk x =
      admm_primal_update_objective ρ h₁ (0 : Z → EReal) A B c yk (x, zk) := rfl

/-- The whole-space argmin set for the ADMM x-subproblem objective. -/
abbrev admm_x_update_argmin
    (ρ : PosReal) (h₁ : X → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (zk : Z) (yk : Y) : Set X :=
  unconstrained_problem_solutions (admm_x_update_objective ρ h₁ A B c zk yk)

/-- Membership in the ADMM x-subproblem argmin set is global minimization on the whole space. -/
@[simp] theorem mem_admm_x_update_argmin_iff
    {ρ : PosReal} {h₁ : X → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y}
    {c : Y} {zk : Z} {yk : Y} {xNext : X} :
    xNext ∈ admm_x_update_argmin ρ h₁ A B c zk yk ↔
      IsMinOn (fun x ↦ admm_primal_update_objective ρ h₁ (0 : Z → EReal) A B c yk (x, zk)) Set.univ xNext := by
  change xNext ∈ unconstrained_problem_solutions (admm_x_update_objective ρ h₁ A B c zk yk) ↔
    IsMinOn (admm_x_update_objective ρ h₁ A B c zk yk) Set.univ xNext
  exact mem_unconstrained_problem_solutions_iff

/-- The ADMM z-subproblem objective obtained by freezing the x-variable in the joint primal update objective. -/
def admm_z_update_objective
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (xNext : X) (yk : Y) : Z → EReal :=
  fun z ↦ admm_primal_update_objective ρ (0 : X → EReal) h₂ A B c yk (xNext, z)

/-- Evaluation of the ADMM z-subproblem objective at a point. -/
@[simp] theorem admm_z_update_objective_apply
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (xNext : X) (yk : Y) (z : Z) :
    admm_z_update_objective ρ h₂ A B c xNext yk z =
      admm_primal_update_objective ρ (0 : X → EReal) h₂ A B c yk (xNext, z) := rfl

/-- The whole-space argmin set for the ADMM z-subproblem objective. -/
abbrev admm_z_update_argmin
    (ρ : PosReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (c : Y) (xNext : X) (yk : Y) : Set Z :=
  unconstrained_problem_solutions (admm_z_update_objective ρ h₂ A B c xNext yk)

/-- Membership in the ADMM z-subproblem argmin set is global minimization on the whole space. -/
@[simp] theorem mem_admm_z_update_argmin_iff
    {ρ : PosReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y}
    {c : Y} {xNext : X} {yk : Y} {zNext : Z} :
    zNext ∈ admm_z_update_argmin ρ h₂ A B c xNext yk ↔
      IsMinOn (fun z ↦ admm_primal_update_objective ρ (0 : X → EReal) h₂ A B c yk (xNext, z)) Set.univ zNext := by
  change zNext ∈ unconstrained_problem_solutions (admm_z_update_objective ρ h₂ A B c xNext yk) ↔
    IsMinOn (admm_z_update_objective ρ h₂ A B c xNext yk) Set.univ zNext
  exact mem_unconstrained_problem_solutions_iff

/-- An alternating ADMM trajectory has initialized x, z, and multiplier sequences and satisfies both block minimization laws and the multiplier update law. -/
class IsADMMAlternatingTrajectory
    (ρ : PosReal) (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y)
    (x0 : X) (z0 : Z) (y0 : Y) : Prop where
  x_zero : x 0 = x0
  z_zero : z 0 = z0
  y_zero : y 0 = y0
  x_step (k : ℕ) : x (k + 1) ∈ admm_x_update_argmin ρ h₁ A B c (z k) (y k)
  z_step (k : ℕ) : z (k + 1) ∈ admm_z_update_argmin ρ h₂ A B c (x (k + 1)) (y k)
  y_step (k : ℕ) : y (k + 1) = admm_multiplier_update ρ A B c (y k) (x (k + 1)) (z (k + 1))

/-- The alternating ADMM trajectory proposition is subsingleton. -/
instance instSubsingletonIsADMMAlternatingTrajectory
    {ρ : PosReal} {h₁ : X → EReal} {h₂ : Z → EReal}
    {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    {x0 : X} {z0 : Z} {y0 : Y} :
    Subsingleton (IsADMMAlternatingTrajectory ρ h₁ h₂ A B c x z y x0 z0 y0) := inferInstance

end
