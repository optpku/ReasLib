/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Map
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of individually chosen left Kan extensions

Left Kan extension is usually exposed as a functor only after every object in the source
functor category is known to admit an extension. This file supplies the objectwise layer: for a
single diagram, it only asks for the extensions of the objects occurring in that diagram and of
its colimit.

The colimit witness is constructed explicitly. A cocone over the chosen left Kan extensions is
restricted along the original functor and composed with the extension units; its source colimit
then descends through the universal property of the chosen left Kan extension. Thus no global
left-Kan-extension functor or family-wide extension hypothesis is required.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace CategoryTheory.Functor.LeftKanExtension

variable {J : Type u₀} [Category.{v₀} J]
variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable (L : A ⥤ B)

namespace diagram

variable (K : J ⥤ (A ⥤ C)) [∀ j, L.HasLeftKanExtension (K.obj j)]

end diagram

namespace diagram

variable {K K' : J ⥤ (A ⥤ C)}
variable [∀ j, L.HasLeftKanExtension (K.obj j)]
variable [∀ j, L.HasLeftKanExtension (K'.obj j)]

namespace map

end map
end diagram

namespace colimit

variable (K : J ⥤ (A ⥤ C)) [HasColimit K]
variable [∀ j, L.HasLeftKanExtension (K.obj j)]
variable [L.HasLeftKanExtension (Limits.colimit K)]

namespace cocone

end cocone

namespace sourceCocone

end sourceCocone

section Naturality

variable {K₁ K₂ : J ⥤ (A ⥤ C)} [HasColimit K₁] [HasColimit K₂]
variable [∀ j, L.HasLeftKanExtension (K₁.obj j)]
variable [∀ j, L.HasLeftKanExtension (K₂.obj j)]
variable [L.HasLeftKanExtension (Limits.colimit K₁)]
variable [L.HasLeftKanExtension (Limits.colimit K₂)]

end Naturality

end colimit

namespace coprod

variable (F G : A ⥤ C) [HasBinaryCoproduct F G]
variable [L.HasLeftKanExtension F] [L.HasLeftKanExtension G]
variable [L.HasLeftKanExtension (F ⨿ G)]

/-- The binary cofan whose point is the chosen left Kan extension of `F ⨿ G` and whose legs
are induced by the two coproduct injections. -/
@[stacks 018C "coproduct cocone for individually chosen left Kan extensions"]
noncomputable def cocone :
    BinaryCofan (L.leftKanExtension F) (L.leftKanExtension G) :=
  BinaryCofan.mk
    (map L (F := F) (G := F ⨿ G) (Limits.coprod.inl : F ⟶ F ⨿ G))
    (map L (F := G) (G := F ⨿ G) (Limits.coprod.inr : G ⟶ F ⨿ G))

/-- The source-coproduct morphism associated to two morphisms out of chosen left Kan
extensions. Its components use the two units before restriction along `L`. -/
@[stacks 018C "source coproduct map for chosen left Kan extensions"]
noncomputable def sourceDesc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    F ⨿ G ⟶ L ⋙ T :=
  Limits.coprod.desc
    (L.leftKanExtensionUnit F ≫ L.whiskerLeft f)
    (L.leftKanExtensionUnit G ≫ L.whiskerLeft g)

/-- The universal descent from the left Kan extension of a coproduct to a common target. -/
@[stacks 018C "descent from the left Kan extension of a coproduct"]
noncomputable def desc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    L.leftKanExtension (F ⨿ G) ⟶ T :=
  (L.leftKanExtension (F ⨿ G)).descOfIsLeftKanExtension
    (L.leftKanExtensionUnit (F ⨿ G)) T (sourceDesc L F G f g)

end coprod

namespace pushout

variable {X Y Z : A ⥤ C} (f : Z ⟶ X) (g : Z ⟶ Y)
variable [HasPushout f g]
variable [L.HasLeftKanExtension X] [L.HasLeftKanExtension Y]
variable [L.HasLeftKanExtension Z]
variable [L.HasLeftKanExtension (Limits.pushout f g)]

namespace sourceDesc

end sourceDesc

end pushout

end CategoryTheory.Functor.LeftKanExtension
