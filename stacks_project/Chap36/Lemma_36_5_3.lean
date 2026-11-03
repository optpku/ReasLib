/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ProjectionFormula.Affine

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 36.5.3: for an affine morphism `f : X ⟶ S` and
`E : D_QCoh(𝒪_S)`, the object `Rf_* Lf^* E` is isomorphic to
`E ⊗ᴸ f_*𝒪_X`. -/

