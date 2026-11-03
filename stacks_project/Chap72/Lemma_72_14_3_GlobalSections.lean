/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.OverField

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.Hom.globalSectionsMap_equalizes :
  ∀ {k : Type u} [Field k] {X : AlgebraicSpace (Spec (of k))}
    (f : X ⟶ ofOver (Over.mk (𝟙 (Spec (of k))))),
    ((Scheme.ΓSpecIso (of k)).inv ≫ (chosenPresentation X).U.hom.appTop) ≫
        (chosenPresentation X).tAppTop =
      ((Scheme.ΓSpecIso (of k)).inv ≫ (chosenPresentation X).U.hom.appTop) ≫
        (chosenPresentation X).sAppTop)

#check (AlgebraicGeometry.AlgebraicSpace.Hom.globalSectionsMap_comp_ι :
  ∀ {k : Type u} [Field k] {X : AlgebraicSpace (Spec (of k))}
    (f : X ⟶ ofOver (Over.mk (𝟙 (Spec (of k))))),
    (globalSectionsRing_ι X).hom.comp (Hom.globalSectionsMap f) =
      Scheme.Hom.globalSectionsMap (chosenPresentation X).U.hom)

end AlgebraicGeometry.AlgebraicSpace
