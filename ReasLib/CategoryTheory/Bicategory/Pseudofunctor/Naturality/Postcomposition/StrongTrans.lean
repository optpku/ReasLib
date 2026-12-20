/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Postcomposition of strong transformations

The pointwise action of a fixed pseudofunctor on strong transformations in a
pseudofunctor bicategory. Modification and hom-category actions live in their
own leaf modules.
-/

@[expose] public section

universe wA vA uA wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Postcomposition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]

namespace StrongTrans

variable {F G H : Pseudofunctor A B}

/-- The object component obtained by postcomposing a strong transformation with a
pseudofunctor. -/
private def postcompApp
    (η : StrongTrans F G) (K : Pseudofunctor B D) (a : A) :
    (F.comp K).obj a ⟶ (G.comp K).obj a :=
  K.map (η.app a)

/-- The naturality isomorphism obtained by postcomposing a strong transformation with a
pseudofunctor. -/
private def postcompNaturality
    (η : StrongTrans F G) (K : Pseudofunctor B D)
    {a b : A} (f : a ⟶ b) :
    (F.comp K).map f ≫ postcompApp η K b ≅
      postcompApp η K a ≫ (G.comp K).map f :=
  (K.mapComp (F.map f) (η.app b)).symm ≪≫
    K.map₂Iso (η.naturality f) ≪≫
      K.mapComp (η.app a) (G.map f)

end StrongTrans

end Postcomposition

end Pseudofunctor

end CategoryTheory
