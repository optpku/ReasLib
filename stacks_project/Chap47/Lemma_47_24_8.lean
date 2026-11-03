/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Finite

@[expose] public section

open CategoryTheory
noncomputable section

universe u

variable {R A : Type u} [CommRing R] [CommRing A]

/- Lemma 47.24.8: for a finite map `φ : R →+* A` of Noetherian rings, upper shriek
along `φ` is naturally isomorphic to derived coextension of scalars `RHom_R(A, -)`. -/

