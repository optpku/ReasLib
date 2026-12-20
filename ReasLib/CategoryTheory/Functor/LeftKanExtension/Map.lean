/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps between individually chosen left Kan extensions

The universal property of a chosen left Kan extension sends a natural transformation between
source functors to a morphism between their chosen extensions.  This file provides that
assumption-minimal operation and its identity, composition, and unit equations.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.LeftKanExtension

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable (L : A ⥤ B)

/-- The universal descent map from an individually chosen left Kan extension. -/
@[stacks 002K "descent from an individually chosen left Kan extension"]
noncomputable def desc (F : A ⥤ C) [L.HasLeftKanExtension F]
    (T : B ⥤ C) (β : F ⟶ L ⋙ T) :
    L.leftKanExtension F ⟶ T :=
  (L.leftKanExtension F).descOfIsLeftKanExtension
    (L.leftKanExtensionUnit F) T β

/-- The universal Hom-equivalence of an individually chosen left Kan extension. -/
@[stacks 002K "Hom equivalence of an individually chosen left Kan extension"]
noncomputable def homEquiv (F : A ⥤ C) [L.HasLeftKanExtension F]
    (T : B ⥤ C) :
    (L.leftKanExtension F ⟶ T) ≃ (F ⟶ L ⋙ T) :=
  (L.leftKanExtension F).homEquivOfIsLeftKanExtension
    (L.leftKanExtensionUnit F) T

/-- A morphism between individually chosen left Kan extensions, obtained from the source
extension's universal property. -/
@[stacks 002K "map between individually chosen left Kan extensions"]
noncomputable def map {F G : A ⥤ C}
    [L.HasLeftKanExtension F] [L.HasLeftKanExtension G] (f : F ⟶ G) :
    L.leftKanExtension F ⟶ L.leftKanExtension G :=
  desc L F (L.leftKanExtension G) (f ≫ L.leftKanExtensionUnit G)

end CategoryTheory.Functor.LeftKanExtension
