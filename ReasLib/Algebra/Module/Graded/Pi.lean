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
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coordinatewise gradings on dependent products

This leaf owns the neutral additive and linear-algebraic construction obtained by taking a
dependent product of internally graded modules.  The coordinate family is dependent: the `k`th
factor may have a different carrier and a different family of homogeneous submodules.  When the
coordinate type is finite, the product grading has the canonical direct-sum decomposition exposed
below.  Algebra, quotient, and source-specific degree data belong in leaves which import this one.
-/

@[expose] public section

open scoped BigOperators DirectSum

noncomputable section

universe u v w x y z a

namespace GradedModule
namespace Pi

variable {R : Type u} [Semiring R]
variable {ι : Type v}
variable {κ : Type w}
variable {M : κ → Type x}
variable [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]

/-- The coordinatewise `d`th homogeneous submodule of a dependent product. -/
@[stacks 052N "coordinatewise product grading"]
def grading (ℳ : ∀ k, ι → Submodule R (M k)) (d : ι) :
    Submodule R (∀ k, M k) :=
  Submodule.pi Set.univ (fun k ↦ ℳ k d)

section Single

variable [DecidableEq κ]

end Single

section GradedAction

variable {ιA : Type a} [VAdd ιA ι]
variable {A : Type y} {σ : Type z} [SetLike σ A]
variable [∀ k, SMul A (M k)]

end GradedAction

section Decomposition

variable [DecidableEq ι] [DecidableEq κ]
variable (ℳ : ∀ k, ι → Submodule R (M k))
variable [∀ k, DirectSum.Decomposition (ℳ k)]

variable [Fintype κ]

end Decomposition

end Pi
end GradedModule
