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
# Maps between individually chosen right Kan extensions

The universal property of a chosen right Kan extension sends a natural transformation between
source functors to a morphism between their chosen extensions.  This file provides that
assumption-minimal operation and its identity, composition, and counit equations.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightKanExtension

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable (L : A ⥤ B)

/-- The universal lift to an individually chosen right Kan extension. -/
@[stacks 002L "lift to an individually chosen right Kan extension"]
noncomputable def lift (F : A ⥤ C) [L.HasRightKanExtension F]
    (T : B ⥤ C) (β : L ⋙ T ⟶ F) :
    T ⟶ L.rightKanExtension F :=
  (L.rightKanExtension F).liftOfIsRightKanExtension
    (L.rightKanExtensionCounit F) T β

/-- The universal Hom-equivalence of an individually chosen right Kan extension. -/
@[stacks 002L "Hom equivalence of an individually chosen right Kan extension"]
noncomputable def homEquiv (F : A ⥤ C) [L.HasRightKanExtension F]
    (T : B ⥤ C) :
    (T ⟶ L.rightKanExtension F) ≃ (L ⋙ T ⟶ F) :=
  (L.rightKanExtension F).homEquivOfIsRightKanExtension
    (L.rightKanExtensionCounit F) T

/-- A morphism between individually chosen right Kan extensions, obtained from the target
extension's universal property. -/
@[stacks 002L "map between individually chosen right Kan extensions",
  stacks 018C "map between individually chosen right Kan extensions"]
noncomputable def map {F G : A ⥤ C}
    [L.HasRightKanExtension F] [L.HasRightKanExtension G] (f : F ⟶ G) :
    L.rightKanExtension F ⟶ L.rightKanExtension G :=
  lift L G (L.rightKanExtension F) (L.rightKanExtensionCounit F ≫ f)

end CategoryTheory.Functor.RightKanExtension
