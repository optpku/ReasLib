/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ToSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Associated quasi-coherent modules on algebraic spaces

An `A`-module `M`, with `A = Γ(X, 𝒪_X)`, determines the quasi-coherent `𝒪_X`-module
`M ⊗_A 𝒪_X` by pulling the affine associated sheaf back along étale maps to `Spec A`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QCoh

end QCoh

end AlgebraicGeometry.AlgebraicSpace

