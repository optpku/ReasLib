/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.GradedMulAction

/-!
# Compatibility of graded modules and algebras

`GradedModule.IsCompatible` expresses compatibility between a natural-number grading on
an algebra `B` over `A` and an integer grading on a `B`-module `M` given by a direct sum
decomposition into `A`-submodules. It requires the `A`- and `B`-actions on `M` to form a
scalar tower over `A → B`. It also requires a homogeneous element of `B` of degree `n`
to send the degree-`d` component of `M` into the degree-`(n + d)` component, with `n`
viewed as an integer.
-/

@[expose] public section

namespace GradedModule

/-- Compatibility of an integer-graded module with a naturally graded algebra. -/
def IsCompatible {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] (𝒜 : ℕ → Submodule A B)
    [GradedAlgebra 𝒜] (ℳ : ℤ → Submodule A M) [DirectSum.Decomposition ℳ] : Prop :=
  IsScalarTower A B M ∧
    ∀ {n : ℕ} {d : ℤ} {b : B} {m : M}, b ∈ 𝒜 n → m ∈ ℳ d → b • m ∈ ℳ ((n : ℤ) + d)

end GradedModule
