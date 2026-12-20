/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.Composition
public import ReasLib.CategoryTheory.InverseSystem.Preorder
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Filtered descent for étale sheaves along inverse systems

Given a cone over an inverse system of schemes, `stagePullbackIso` compares pullback
along one cone projection with pullback through a later stage. `HasFilteredDescent`
asks that objects with a prescribed sheaf property come from some stage, that
morphisms between their pullbacks come from a later stage, and that equality of
parallel morphisms after pullback already holds at a later stage.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.Constructible

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})
variable (c : Cone D)

/-- The canonical comparison from inverse image along a cone projection to inverse image
along a later-stage transition followed by the later cone projection. -/
noncomputable def stagePullbackIso
    {A : Type v} [Category.{w} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    [∀ (S T : Scheme.{u}) (f : T ⟶ S) (P : S.Etaleᵒᵖ ⥤ A),
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
    {i j : I} (hij : i ≤ j) :
    (CategoryTheory.Sheaf.smallEtaleInverseImage (c.π.app (OrderDual.toDual i)) A) ≅
      (CategoryTheory.Sheaf.smallEtaleInverseImage
          (OrderDualInverseSystem.transitionMap D hij) A) ⋙
        (CategoryTheory.Sheaf.smallEtaleInverseImage (c.π.app (OrderDual.toDual j)) A) := by
  exact eqToIso (congrArg (fun h : c.pt ⟶ D.obj (OrderDual.toDual i) ↦
      CategoryTheory.Sheaf.smallEtaleInverseImage h A)
      (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))).symm) ≪≫
    AlgebraicGeometry.Scheme.smallEtaleSheafPullbackCompIso
      (c.π.app (OrderDual.toDual j))
      (OrderDualInverseSystem.transitionMap D hij)

/-- A coefficient-valued sheaf property satisfies filtered descent when objects, morphisms,
and equality of parallel morphisms descend along the directed inverse system. -/
def HasFilteredDescent
    {A : Type v} [Category.{w} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    [∀ (S T : Scheme.{u}) (f : T ⟶ S) (Q : S.Etaleᵒᵖ ⥤ A),
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension Q]
    (P : ∀ S : Scheme.{u}, Sheaf S.smallEtaleTopology A → Prop) : Prop :=
  (∀ F : Sheaf c.pt.smallEtaleTopology A, P c.pt F →
    ∃ (i : I) (G : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology A),
      P (D.obj (OrderDual.toDual i)) G ∧
        Nonempty ((CategoryTheory.Sheaf.smallEtaleInverseImage
          (c.π.app (OrderDual.toDual i)) A).obj G ≅ F)) ∧
  (∀ (i : I) (F G : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology A),
    P (D.obj (OrderDual.toDual i)) F → P (D.obj (OrderDual.toDual i)) G →
    ∀ α : (CategoryTheory.Sheaf.smallEtaleInverseImage
      (c.π.app (OrderDual.toDual i)) A).obj F ⟶
      (CategoryTheory.Sheaf.smallEtaleInverseImage
        (c.π.app (OrderDual.toDual i)) A).obj G,
      ∃ (j : I) (hij : i ≤ j)
        (β : (CategoryTheory.Sheaf.smallEtaleInverseImage
          (OrderDualInverseSystem.transitionMap D hij) A).obj F ⟶
          (CategoryTheory.Sheaf.smallEtaleInverseImage
            (OrderDualInverseSystem.transitionMap D hij) A).obj G),
        α = (stagePullbackIso D c hij).hom.app F ≫
          (CategoryTheory.Sheaf.smallEtaleInverseImage
            (c.π.app (OrderDual.toDual j)) A).map β ≫
          (stagePullbackIso D c hij).inv.app G) ∧
  (∀ (i : I) (F G : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology A),
    P (D.obj (OrderDual.toDual i)) F → P (D.obj (OrderDual.toDual i)) G →
    ∀ α β : F ⟶ G,
      (CategoryTheory.Sheaf.smallEtaleInverseImage
        (c.π.app (OrderDual.toDual i)) A).map α =
        (CategoryTheory.Sheaf.smallEtaleInverseImage
          (c.π.app (OrderDual.toDual i)) A).map β →
      ∃ (j : I) (hij : i ≤ j),
        (CategoryTheory.Sheaf.smallEtaleInverseImage
          (OrderDualInverseSystem.transitionMap D hij) A).map α =
          (CategoryTheory.Sheaf.smallEtaleInverseImage
            (OrderDualInverseSystem.transitionMap D hij) A).map β)

end AlgebraicGeometry.Scheme.Etale.Constructible
