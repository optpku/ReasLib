/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Naturality

@[expose] public section

/-!
# Naturality of the bounded-below homotopy functor

Natural transformations and natural isomorphisms of additive functors descend to the
bounded-below homotopy categories. Their components are determined by the ambient
homotopy-category action.
-/

noncomputable section

open CategoryTheory
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Plus

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An additive natural transformation induces a natural transformation on
bounded-below homotopy categories. -/
@[stacks 014X "bounded-below homotopy natural transformation"]
noncomputable def natTrans (α : F ⟶ G) :
    F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus :=
  (HomotopyCategory.plus D).liftNatTrans
    (fun K => (F.mapHomotopyCategoryPlus.obj K).property)
    (fun K => (G.mapHomotopyCategoryPlus.obj K).property)
    (Functor.whiskerLeft (HomotopyCategory.Plus.ι C)
      (NatTrans.mapHomotopyCategory α (up ℤ)))

namespace natTrans

end natTrans

end CategoryTheory.Functor.Homotopy.Plus
