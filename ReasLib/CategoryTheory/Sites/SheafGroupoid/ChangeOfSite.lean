/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.Pushforward.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# Quotient stacks and inverse image

The unit of continuous sheaf inverse image sends a section over `T` to a
section over `u(T)`. Restriction along `T' ⟶ u(T)` defines a functor from
the prelocalized pushforward to the inverse-image section prestack. Localization
and stackification give the comparison of quotient stacks.
-/

@[expose] public section

noncomputable section

universe uC vC uD vD a w

namespace CategoryTheory.SheafGroupoid

open Limits Opposite Pseudofunctor.CoGrothendieck

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [u.IsContinuous J K] [HasWeakSheafify K (Type a)]
variable [∀ P : Cᵒᵖ ⥤ Type a, u.op.HasLeftKanExtension P]
variable [PreservesFiniteLimits (u.sheafPullback (Type a) J K)]
variable [HasPullbacks (Sheaf J (Type a))] [HasPullbacks (Sheaf K (Type a))]
variable {B : Sheaf J (Type a)}

/-- A section transported by the sheaf-adjunction unit and then restricted
along a morphism into the image of its original domain. -/
def inverseImageSection (F : Sheaf J (Type a)) {T : C} {T' : D}
    (φ : T' ⟶ u.obj T) (x : F.obj.obj (op T)) :
    ((u.sheafPullback (Type a) J K).obj F).obj.obj (op T') :=
  ((u.sheafPullback (Type a) J K).obj F).obj.map φ.op
    ((u.sheafPushforwardContinuousObjObjIso (Type a)
      ((u.sheafPullback (Type a) J K).obj F) T).hom
      (((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T) x))

variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

variable [Small.{w} D]

end CategoryTheory.SheafGroupoid
