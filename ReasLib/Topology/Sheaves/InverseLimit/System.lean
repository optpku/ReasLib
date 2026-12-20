/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.InverseLimit.PullbackSections
public import ReasLib.Topology.Sheaves.Pushforward.SectionFamilies

/-!
# Compatible sheaf systems over inverse limits of spaces

This module packages sheaves on the stages of an inverse system of spaces together with their
compatible transition maps.  It constructs the induced diagram on the limit space and the
canonical comparison maps on sections over inverse images of opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Sheaf
open TopCat.Presheaf.Pushforward renaming id → pushforwardId

noncomputable section

universe u v w

namespace TopCat.Sheaf.InverseLimit

variable {C : Type (w + 1)} [Category.{w} C]
variable {I : Type u} [Category.{v} I] {F : I ⥤ TopCat.{w}}

/-- A compatible inverse system of `C`-valued sheaves on a diagram of spaces.  For
`a : j ⟶ i`, `stageMap a` is a morphism `𝓕ᵢ ⟶ (F.map a)∗ 𝓕ⱼ`. -/
structure SheafSystem (F : I ⥤ TopCat.{w}) where
  /-- The sheaf on the stage indexed by `i`. -/
  stageSheaf : ∀ i : I, (F.obj i).Sheaf C
  /-- The pushforward-form transition morphism associated to `a : j ⟶ i`. -/
  stageMap : ∀ {j i : I} (a : j ⟶ i),
    stageSheaf i ⟶ (pushforward C (F.map a)).obj (stageSheaf j)
  /-- The transition attached to an identity arrow is the canonical identity comparison. -/
  stageMap_id : ∀ i : I,
    stageMap (𝟙 i) =
      ⟨(pushforwardId (stageSheaf i).presheaf).inv ≫
        (TopCat.Presheaf.pushforwardEq (F.map_id i) (stageSheaf i).presheaf).inv⟩
  /-- Transition morphisms respect composition in the inverse system. -/
  stageMap_comp : ∀ {i j k : I} (a : j ⟶ i) (b : k ⟶ j),
    stageMap (b ≫ a) =
      ⟨(stageMap a ≫ (pushforward C (F.map a)).map (stageMap b)).1 ≫
        (TopCat.Presheaf.pushforwardEq (F.map_comp b a) (stageSheaf k).presheaf).inv⟩

namespace SheafSystem

/-- Construct a compatible sheaf system from its stage sheaves, transitions, and laws. -/
def of (stageSheaf : ∀ i : I, (F.obj i).Sheaf C)
    (stageMap : ∀ {j i : I} (a : j ⟶ i),
      stageSheaf i ⟶ (pushforward C (F.map a)).obj (stageSheaf j))
    (stageMap_id : ∀ i : I,
      stageMap (𝟙 i) =
        ⟨(pushforwardId (stageSheaf i).presheaf).inv ≫
          (TopCat.Presheaf.pushforwardEq (F.map_id i) (stageSheaf i).presheaf).inv⟩)
    (stageMap_comp : ∀ {i j k : I} (a : j ⟶ i) (b : k ⟶ j),
      stageMap (b ≫ a) =
        ⟨(stageMap a ≫ (pushforward C (F.map a)).map (stageMap b)).1 ≫
          (TopCat.Presheaf.pushforwardEq (F.map_comp b a) (stageSheaf k).presheaf).inv⟩) :
    SheafSystem (C := C) F :=
  { stageSheaf := stageSheaf
    stageMap := stageMap
    stageMap_id := stageMap_id
    stageMap_comp := stageMap_comp }

section

variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]

/-- The transition `F.map a`-map in pullback form
`(F.map a)⁻¹ 𝓕ᵢ ⟶ 𝓕ⱼ`. -/
noncomputable def stagePullbackMap (system : SheafSystem (C := C) F) {j i : I} (a : j ⟶ i) :
    ((F.map a)⁻¹).obj (system.stageSheaf i) ⟶ system.stageSheaf j :=
  ((pullbackPushforwardAdjunction C (F.map a)).homEquiv
    (system.stageSheaf i) (system.stageSheaf j)).symm (system.stageMap a)

end

/-- For `A = (a : j ⟶ i)` in `Over i`, the inverse image `fₐ⁻¹(U)` on `F.obj j`. -/
abbrev projectionOpen (i : I) (U : Opens (F.obj i)) (A : Over i) :
    Opens (F.obj A.left) :=
  (Opens.map (F.map A.hom)).obj U

section

variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasLimit F]

/-- The canonical transition between the pullbacks of stage sheaves to the limit space. -/
noncomputable def limitPullbackMap (system : SheafSystem (C := C) F) {A B : Iᵒᵖ} (a : A ⟶ B) :
    ((limit.π F A.unop)⁻¹).obj (system.stageSheaf A.unop) ⟶
      ((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop) :=
  eqToHom
      (congrArg
        (fun q : limit F ⟶ F.obj A.unop ↦
          ((q⁻¹).obj (system.stageSheaf A.unop)))
        (limit.w F a.unop).symm) ≫
    (pullbackComp (A := C)
      (limit.π F B.unop) (F.map a.unop)).inv.app (system.stageSheaf A.unop) ≫
    ((limit.π F B.unop)⁻¹).map (system.stagePullbackMap a.unop)

/-- The inverse image `pᵢ⁻¹(U)` on the inverse-limit space. -/
abbrev limitProjectionOpen (i : I) (U : Opens (F.obj i)) :
    Opens (limit F : TopCat.{w}) :=
  (Opens.map (limit.π F i)).obj U

end

end SheafSystem

end TopCat.Sheaf.InverseLimit
