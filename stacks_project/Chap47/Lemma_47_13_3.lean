/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.RHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory.InternalHom

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B]

/- Lemma 47.13.3: Let `φ : A → B` be a ring homomorphism. Restricting the derived coextension
`RHom_A(B, K)` to `A` identifies it with canonical derived `RHom` over `A`; degreewise this
gives the corresponding `Ext` identification. -/

end CategoryTheory.ModuleCat
