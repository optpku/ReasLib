/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.ConstrainedFunction

/-!
# The two-block ADMM problem

The alternating direction method of multipliers splits an extended-real objective
as `h₁ x + h₂ z` and couples the blocks through `A x + B z = c`.
`admm_problem_value` takes the infimum of the objective extended by `⊤`
off the feasible set. `IsADMMConvexObjectivePair` packages properness, lower
semicontinuity, and convexity of both block objectives.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}

/-- The two-block objective on a product space is the sum of the two component objectives. -/
abbrev admm_objective (h₁ : X → EReal) (h₂ : Z → EReal) : X × Z → EReal :=
  (h₁ ∘ Prod.fst) + (h₂ ∘ Prod.snd)

/-- Evaluating the two-block objective at a pair gives the sum of its component values. -/
@[simp] theorem admm_objective_apply
    (h₁ : X → EReal) (h₂ : Z → EReal) (x : X) (z : Z) :
    admm_objective h₁ h₂ (x, z) = h₁ x + h₂ z :=
  rfl

end

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable {𝕜 : Type*} [Semiring 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommMonoid Z] [Module 𝕜 Z]
variable [AddCommMonoid Y] [Module 𝕜 Y]

/-- The affine feasible set consists of pairs satisfying `A x + B z = c`. -/
def admm_feasible_set
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : Set (X × Z) :=
  {xz | A xz.1 + B xz.2 = c}

/-- A pair is feasible exactly when it satisfies the affine constraint. -/
@[simp] theorem mem_admm_feasible_set
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) (x : X) (z : Z) :
    (x, z) ∈ admm_feasible_set A B c ↔ A x + B z = c :=
  Iff.rfl

/-- The two-block primal value is the infimum of the objective extended by `⊤` outside the
affine feasible set. -/
def admm_problem_value
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : EReal :=
  sInf (Set.range (constrained_problem_objective
    (admm_objective h₁ h₂) (admm_feasible_set A B c)))

/-- The two-block primal value is the infimum of the constrained objective values. -/
theorem admm_problem_value_eq_sInf
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) :
    admm_problem_value h₁ h₂ A B c =
      sInf (Set.range (constrained_problem_objective
        (admm_objective h₁ h₂) (admm_feasible_set A B c))) :=
  rfl

end

section

variable {X : Type u} {Z : Type v}
variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
variable [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]

/-- Both block objectives are proper, lower semicontinuous, and convex. -/
class IsADMMConvexObjectivePair
    (h₁ : X → EReal) (h₂ : Z → EReal) : Prop
    extends IsProperExtendedRealFunction h₁ where
  h₂_proper : IsProperExtendedRealFunction h₂
  h₁_closed : LowerSemicontinuous h₁
  h₂_closed : LowerSemicontinuous h₂
  h₁_convex : is_convex_function h₁
  h₂_convex : is_convex_function h₂

end
