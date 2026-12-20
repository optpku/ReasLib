/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps between pointwise left-Kan-extension colimits

A morphism in the target category reindexes the corresponding costructured-arrow categories.
This leaf specializes the general change-of-index comparison to their colimits, records its
computation on injections, and compares it with the structure map of Mathlib's chosen left Kan
extension.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.LeftKanExtension

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {H : Type u₃} [Category.{v₃} H]
variable (L : C ⥤ D) (F : C ⥤ H)

/-- For a fully faithful functor, the unit of the chosen pointwise left Kan extension is an
isomorphism. The inverse is extracted from Mathlib's pointwise universal property, without a
family-wide left-Kan-extension hypothesis. -/
@[stacks 002K "unit isomorphism of a pointwise left Kan extension"]
noncomputable def unitIso [L.Full] [L.Faithful] [L.HasPointwiseLeftKanExtension F] :
    F ≅ L ⋙ L.leftKanExtension F :=
  @asIso _ _ _ _ (leftKanExtensionUnit L F)
    ((isPointwiseLeftKanExtensionOfIsLeftKanExtension (F := F)
      (L.leftKanExtension F) (leftKanExtensionUnit L F)).isIso_hom)

/-- The map between pointwise left-Kan-extension colimits induced by a morphism of target
objects. It is the general colimit comparison for `CostructuredArrow.map f`. -/
@[stacks 002K "map between pointwise left-Kan-extension colimits"]
noncomputable def colimitMap {X Y : D} (f : X ⟶ Y)
    [HasColimit (CostructuredArrow.proj L X ⋙ F)]
    [HasColimit (CostructuredArrow.proj L Y ⋙ F)] :
    colimit (CostructuredArrow.proj L X ⋙ F) ⟶
      colimit (CostructuredArrow.proj L Y ⋙ F) :=
  colimitComparison (H := CostructuredArrow.map f)
    (M := CostructuredArrow.proj L X ⋙ F)
    (N := CostructuredArrow.proj L Y ⋙ F) (𝟙 _)

end CategoryTheory.Functor.LeftKanExtension
