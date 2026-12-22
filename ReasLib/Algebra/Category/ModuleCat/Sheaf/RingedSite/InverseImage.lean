/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of modules on ringed sites

This file owns the change-of-rings data common to inverse-image constructions for module sheaves.
It is independent of any particular complex, such as a de Rham or cotangent complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.InverseImage

/-- The inverse-image functor on commutative ring sheaves along a continuous functor of sites. -/
abbrev ringPullback
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P] :
    Sheaf J CommRingCat.{max u v} ⥤ Sheaf K CommRingCat.{max u v} :=
  F.sheafPullback CommRingCat J K

/-- The inverse image of a morphism of commutative ring sheaves. -/
@[stacks 08TM "inverse-image ring-sheaf morphism"]
abbrev ringPullbackMap
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    {O₁ O₂ : Sheaf J CommRingCat.{max u v}} (f : O₁ ⟶ O₂) :
    (ringPullback (J := J) (K := K) F).obj O₁ ⟶
      (ringPullback (J := J) (K := K) F).obj O₂ :=
  (ringPullback (J := J) (K := K) F).map f

/-- The inverse image of the underlying ring sheaf, formed directly in `RingCat`. -/
abbrev underlyingRingPullback
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K RingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ RingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) : Sheaf K RingCat.{max u v} :=
  (F.sheafPullback RingCat.{max u v} J K).obj (Sheaf.ringSheafOfComm O)

/-- The unit of commutative-ring sheaf inverse image along a continuous functor of sites. -/
abbrev ringUnit
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) :
    O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj
      ((ringPullback (J := J) (K := K) F).obj O) :=
  (F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).unit.app O

/-- The unit of inverse image applied directly to the underlying ring sheaf. -/
abbrev underlyingRingUnit
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K RingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ RingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) :
    Sheaf.ringSheafOfComm O ⟶
      (F.sheafPushforwardContinuous RingCat.{max u v} J K).obj
        (underlyingRingPullback (J := J) (K := K) F O) :=
  (F.sheafAdjunctionContinuous RingCat.{max u v} J K).unit.app (Sheaf.ringSheafOfComm O)

/-- Transpose an adjoint-side morphism of commutative ring sheaves to the inverse-image side. -/
noncomputable def adjointMap
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    {O : Sheaf J CommRingCat.{max u v}} {O' : Sheaf K CommRingCat.{max u v}}
    (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O') :
    (ringPullback (J := J) (K := K) F).obj O ⟶ O' :=
  ((F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).homEquiv _ _).symm g

/-- Forget commutativity in an adjoint-side ring-sheaf morphism, obtaining the structure map used
for inverse image of module sheaves. -/
abbrev underlyingMap
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    {O : Sheaf J CommRingCat.{max u v}} {O' : Sheaf K CommRingCat.{max u v}}
    (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O') :
    Sheaf.ringSheafOfComm O ⟶
      (F.sheafPushforwardContinuous RingCat.{max u v} J K).obj (Sheaf.ringSheafOfComm O') :=
  (sheafCompose J (forget₂ CommRingCat RingCat.{max u v})).map g

/-- Naturality of the inverse-image unit gives the canonical adjoint-side square for a
commutative-ring sheaf morphism. -/
theorem ringUnitSquare
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    {O O' : Sheaf J CommRingCat.{max u v}} (f : O ⟶ O') :
    CommSq (ringUnit (J := J) (K := K) F O) f
      ((F.sheafPushforwardContinuous CommRingCat.{max u v} J K).map
        ((ringPullback (J := J) (K := K) F).map f))
      (ringUnit (J := J) (K := K) F O') := by
  exact ⟨((F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).unit.naturality f).symm⟩

/-- Transposing the inverse-image unit gives the identity of the pulled-back ring sheaf. -/
@[simp]
theorem adjointMap_ringUnit
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) :
    adjointMap (J := J) (K := K) F (ringUnit (J := J) (K := K) F O) = 𝟙 _ := by
  exact (F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).homEquiv_symm_unit O

/-- The transpose of the inverse-image unit is canonically invertible. -/
instance adjointMap_ringUnit_isIso
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) :
    IsIso (adjointMap (J := J) (K := K) F
      (ringUnit (J := J) (K := K) F O)) := by
  rw [adjointMap_ringUnit]
  infer_instance

/-- The structure map defining inverse image of modules over the underlying ring sheaf. -/
abbrev structureMap
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v}) :
    Sheaf.ringSheafOfComm O ⟶
      (F.sheafPushforwardContinuous RingCat.{max u v} J K).obj
        (Sheaf.ringSheafOfComm ((ringPullback (J := J) (K := K) F).obj O)) :=
  (sheafCompose J (forget₂ CommRingCat RingCat.{max u v})).map
    (ringUnit (J := J) (K := K) F O)

/-- Inverse image of module sheaves along the structure map induced by a commutative ring
sheaf. -/
noncomputable abbrev modulePullback
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v})
    [(SheafOfModules.pushforward (structureMap (J := J) (K := K) F O)).IsRightAdjoint] :
    ringedSiteModuleCategory J O ⥤
      ringedSiteModuleCategory K ((ringPullback (J := J) (K := K) F).obj O) :=
  SheafOfModules.pullback (structureMap (J := J) (K := K) F O)

/-- Inverse image of module sheaves formed directly from the unit on the underlying ring sheaf. -/
noncomputable abbrev underlyingModulePullback
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K RingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ RingCat.{max u v}, F.op.HasLeftKanExtension P]
    (O : Sheaf J CommRingCat.{max u v})
    [(SheafOfModules.pushforward
      (underlyingRingUnit (J := J) (K := K) F O)).IsRightAdjoint] :
    ringedSiteModuleCategory J O ⥤
      SheafOfModules (underlyingRingPullback (J := J) (K := K) F O) :=
  SheafOfModules.pullback (underlyingRingUnit (J := J) (K := K) F O)

/-- The canonical comparison between forgetting commutativity after pullback and pulling back the
underlying ring sheaf. -/
noncomputable def ringSheafPullbackIso
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
    [HasWeakSheafify K CommRingCat.{max u v}]
    [HasWeakSheafify K RingCat.{max u v}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ RingCat.{max u v}, F.op.HasLeftKanExtension P]
    [(forget₂ CommRingCat RingCat.{max u v}).PreservesLeftKanExtensions F.op]
    [K.PreservesSheafification (forget₂ CommRingCat RingCat.{max u v})]
    (O : Sheaf J CommRingCat.{max u v}) :
    Sheaf.ringSheafOfComm ((ringPullback (J := J) (K := K) F).obj O) ≅
      underlyingRingPullback (J := J) (K := K) F O :=
  (Functor.sheafPullback.compSheafComposeIso F
    (forget₂ CommRingCat RingCat.{max u v}) J K).app O

namespace Factorization

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify K CommRingCat.{max u v}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
variable {O : Sheaf J CommRingCat.{max u v}}
variable {O' : Sheaf K CommRingCat.{max u v}}

/-- The underlying ring-sheaf map of the adjoint-side coefficient morphism. -/
@[stacks 03D6 "underlying adjoint coefficient map"]
noncomputable abbrev underlyingAdjointMap
    (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O') :
    Sheaf.ringSheafOfComm ((ringPullback (J := J) (K := K) F).obj O) ⟶ Sheaf.ringSheafOfComm O' :=
  (sheafCompose K (forget₂ CommRingCat RingCat.{max u v})).map
    (adjointMap (J := J) (K := K) F g)

/-- The adjoint-side coefficient map factors through the inverse-image unit and its transpose. -/
theorem adjointMap_factorization
    (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O') :
    ringUnit (J := J) (K := K) F O ≫
        (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).map
          (adjointMap (J := J) (K := K) F g) =
      g := by
  exact ((F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).homEquiv _ _).apply_symm_apply g

/-- After forgetting commutativity, the full coefficient map factors through the inverse-image
unit followed by the underlying adjoint-side map. -/
theorem underlyingMap_factorization
    (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O') :
    structureMap (J := J) (K := K) F O ≫
        (F.sheafPushforwardContinuous RingCat.{max u v} J K).map
          (underlyingAdjointMap (J := J) (K := K) F g) =
      underlyingMap (J := J) (K := K) F g := by
  exact congrArg ((sheafCompose J (forget₂ CommRingCat RingCat.{max u v})).map)
    (adjointMap_factorization F g)

section ComplexAPI

variable {ι : Type*} (c : ComplexShape ι)
variable (g : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O')
variable [(SheafOfModules.pushforward
  (structureMap (J := J) (K := K) F O)).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars
  (underlyingAdjointMap (J := J) (K := K) F g)).IsRightAdjoint]
variable [(SheafOfModules.pushforward
  (underlyingMap (J := J) (K := K) F g)).IsRightAdjoint]

end ComplexAPI

end Factorization

namespace UnderlyingRing

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify K CommRingCat.{max u v}]
variable [HasWeakSheafify K RingCat.{max u v}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ RingCat.{max u v}, F.op.HasLeftKanExtension P]
variable (O : Sheaf J CommRingCat.{max u v})
variable [(SheafOfModules.pushforward
  (structureMap (J := J) (K := K) F O)).IsRightAdjoint]
variable [(SheafOfModules.pushforward
  (underlyingRingUnit (J := J) (K := K) F O)).IsRightAdjoint]

namespace Complex

end Complex

variable [(forget₂ CommRingCat RingCat.{max u v}).PreservesLeftKanExtensions F.op]
variable [K.PreservesSheafification (forget₂ CommRingCat RingCat.{max u v})]

namespace Complex

end Complex

end UnderlyingRing

end SheafOfModules.RingedSite.InverseImage
