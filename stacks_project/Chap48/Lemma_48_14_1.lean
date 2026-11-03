/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.EffectiveCartierDuality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 48.14.1: for an effective Cartier divisor `i : D ⟶ X`, the right-adjoint
derived internal Hom `Rℓom(𝒪_D, 𝒪_X)` is canonically isomorphic in `D(𝒪_D)` to the
normal sheaf of `i`, placed in degree `1`. -/

