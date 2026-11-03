/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.FormalGlueing

/-!
# Formal glueing of quasi-coherent modules

The category `QCoh(Y → X, Z)` of triples `(H, G, φ)` is the categorical pullback of
quasi-coherent pullback along `f|_V : V ⟶ U` and along `j' : V ⟶ Y`. The canonical
functor `QCoh X ⥤ QCoh(Y → X, Z)` sends `F` to `(F|_U, f^* F, can)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.ObjectProperty
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing
