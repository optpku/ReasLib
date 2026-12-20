/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Action.NatInt

/-!
# Extending an internal natural grading to the integers

An internally `ℕ`-graded module has a canonical `ℤ`-indexed presentation obtained by putting the
negative pieces equal to `⊥`.  This leaf is about submodule families on one module; the separate
`DirectSum.natToIntGrading` leaf handles direct-sum carriers.
-/

@[expose] public section

noncomputable section

universe uR uM

namespace DirectSum.Decomposition

variable {R : Type uR} [Semiring R]
variable {M : Type uM} [AddCommMonoid M] [Module R M]

/-- Extend an internal `ℕ`-grading by zero to an internal `ℤ`-grading. -/
@[reducible, stacks 00K8 "internal natural grading extended to integers", stacks 00K3]
def natToIntGrading
    (𝒩 : ℕ → Submodule R M) (d : ℤ) : Submodule R M :=
  if 0 ≤ d then 𝒩 d.toNat else ⊥

/-- The original component and its integer extension are linearly equivalent. -/
@[stacks 00K8 "natural component equivalence in integer grading", stacks 00K3]
def natToIntGradingEquiv
    (𝒩 : ℕ → Submodule R M) (n : ℕ) :
    𝒩 n ≃ₗ[R] natToIntGrading 𝒩 (n : ℤ) :=
  LinearEquiv.ofEq _ _ rfl

/-- The map from a natural homogeneous component into its matching integer direct-sum slot.

This named linear map keeps the reindexing data visible to downstream constructions instead of
making it an opaque component of a chosen decomposition instance. -/
@[stacks 00K8 "natural-to-integer component inclusion", stacks 00K3]
noncomputable def natToIntComponentMap
    (𝒩 : ℕ → Submodule R M) (n : ℕ) :
    𝒩 n →ₗ[R] DirectSum ℤ (fun d ↦ natToIntGrading 𝒩 d) :=
  (DirectSum.lof R ℤ (fun d ↦ natToIntGrading 𝒩 d) (n : ℤ)).comp
    (natToIntGradingEquiv 𝒩 n).toLinearMap

/-- Lift all natural homogeneous components into their matching integer slots using the canonical
linear universal property of `DirectSum`. -/
@[stacks 00K8 "natural-to-integer direct-sum lift", stacks 00K3]
noncomputable def natToIntLift
    (𝒩 : ℕ → Submodule R M) :
    DirectSum ℕ (fun n ↦ 𝒩 n) →ₗ[R]
      DirectSum ℤ (fun d ↦ natToIntGrading 𝒩 d) :=
  DirectSum.toModule R ℕ
    (DirectSum ℤ (fun d ↦ natToIntGrading 𝒩 d))
    (natToIntComponentMap 𝒩)

/-- The decomposition map for the integer extension. -/
@[stacks 00K8 "integer extension decomposition map", stacks 00K3]
noncomputable def natToIntDecompose
    (𝒩 : ℕ → Submodule R M) [DirectSum.Decomposition 𝒩] :
    M →ₗ[R] DirectSum ℤ (fun d ↦ natToIntGrading 𝒩 d) :=
  (natToIntLift 𝒩).comp (DirectSum.decomposeLinearEquiv 𝒩).toLinearMap

universe uA uσ

variable {A : Type uA} {σ : Type uσ} [SetLike σ A]
variable [SMulZeroClass A M]

end DirectSum.Decomposition

end
