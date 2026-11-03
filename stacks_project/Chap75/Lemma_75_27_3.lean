/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.FlatPullbackSections

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FlatPullbackSections

open AlgebraicGeometry.AlgebraicSpace CategoryTheory.HomotopyColimit
open CategoryTheory.MonoidalClosed

/- Lemma 75.27.3 (1): for a flat morphism `f : U ⟶ X` of algebraic spaces of finite
presentation over a ring `A`, there is an inverse system `L : ℕᵒᵖ ⥤ D(𝒪_X)` of
perfect objects such that `K ↦ RΓ(U, Lf^* K)` is functorially its sequential
`RHom` homotopy-colimit presentation in `D(A)`. -/

/- Lemma 75.27.3 (2): for a flat morphism `f : U ⟶ X` of algebraic spaces of finite
presentation over a ring `A`, there is a direct system `E : ℕ ⥤ D(𝒪_X)` of perfect
objects such that `K ↦ RΓ(U, Lf^* K)` is functorially the sequential homotopy
colimit of `K ↦ RΓ(X, Eₙ ⊗ᴸ K)` in `D(A)`. -/

end AlgebraicGeometry.AlgebraicSpace.FlatPullbackSections
