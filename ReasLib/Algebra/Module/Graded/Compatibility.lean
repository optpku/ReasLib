/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.GradedMulAction

@[expose] public section

namespace GradedModule

/-- Compatibility of an integer-graded module with a naturally graded algebra. -/
def IsCompatible {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] (𝒜 : ℕ → Submodule A B)
    [GradedAlgebra 𝒜] (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ] : Prop :=
  IsScalarTower A B M ∧
    ∀ {n : ℕ} {d : ℤ} {b : B} {m : M}, b ∈ 𝒜 n → m ∈ ℳ d → b • m ∈ ℳ ((n : ℤ) + d)

end GradedModule
