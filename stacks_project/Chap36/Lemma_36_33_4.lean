/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FlatPullbackSections

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FlatPullbackSections

open RingedSpace.ModuleDerived CategoryTheory.HomotopyColimit

/- Lemma 36.33.4 (1): for a flat finitely presented map `f : U ⟶ X`, with `X`
finitely presented over `A`, there is an inverse system `L : ℕᵒᵖ ⥤ D(𝒪_X)` of perfect
objects such that `K ↦ RΓ(U, Lf^*K)` is functorially its sequential `RHom` homotopy-colimit
presentation in `D(A)`. -/

/- Lemma 36.33.4 (2): for a flat finitely presented map `f : U ⟶ X`, with `X`
finitely presented over `A`, there is a direct system `E : ℕ ⥤ D(𝒪_X)` of perfect objects
such that `K ↦ RΓ(U, Lf^*K)` is functorially the sequential homotopy colimit of
`K ↦ RΓ(X, Eₙ ⊗ᴸ K)` in `D(A)`. -/

end AlgebraicGeometry.Scheme.FlatPullbackSections
