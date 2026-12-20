/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Colimits
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PushforwardAdjunction
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Extension by zero for presheaves of modules on open subspaces

This module owns the module-presheaf specialization of extension by an initial object along an
open subspace inclusion. The coefficient-category-generic construction and its presheaf
adjunction are owned by `TopCat.Presheaf.ExtensionByInitial`; sheafification and the sheaf-level
adjunction live in the corresponding `TopCat.Sheaf.ExtensionByInitial` owner.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace TopologicalSpace.Opens
open CategoryTheory.Limits
open TopCat.Opens.Subspace
open scoped ZeroObject

noncomputable section

universe u w

section Modules

variable {X : TopCat.{u}}

namespace PresheafOfModules.OpenSubset.ExtensionByZero

/-- The chosen initial object of `AddCommGrpCat` has a subsingleton carrier. -/
-- Local instance justification (instance diamond): keep the initial-object carrier fact scoped
-- to the extension construction instead of competing globally with zero-object instances.
local instance instSubsingletonInitialAddCommGrpCat :
    Subsingleton (⊥_ AddCommGrpCat.{u}) :=
  AddCommGrpCat.subsingleton_of_isZero initialIsInitial.isZero

/-- The chosen zero object of `AddCommGrpCat` has a subsingleton carrier. -/
-- Local instance justification (instance diamond): keep the zero-object carrier fact scoped to
-- the extension construction instead of competing globally with initial-object instances.
local instance instSubsingletonZeroAddCommGrpCat :
    Subsingleton (0 : AddCommGrpCat.{u}) :=
  AddCommGrpCat.subsingleton_of_isZero (isZero_zero _)

end PresheafOfModules.OpenSubset.ExtensionByZero

namespace PresheafOfModules.OpenSubset.ExtensionByZero

end PresheafOfModules.OpenSubset.ExtensionByZero

namespace PresheafOfModules.OpenSubset.ExtensionByZero

end PresheafOfModules.OpenSubset.ExtensionByZero

end Modules

section ModuleAdjunction

variable {X : TopCat.{w}}

namespace PresheafOfModules.OpenSubset.ExtensionByZero

/-- A pair of coefficient-ring maps for an open subspace inclusion that are mates for the
open-image/open-preimage adjunction.  This is the coefficient data needed to identify
extension by zero with the left adjoint of restriction on module presheaves. -/
@[ext]
structure RingMapMate
    (U : Opens X) (𝒪X : X.Presheaf RingCat.{w})
    (𝒪U : (space U).Presheaf RingCat.{w}) where
  /-- The ambient coefficient map into the open-subset pushforward. -/
  toPushforward :
    𝒪X ⟶ (TopCat.Presheaf.pushforward RingCat (inclusion U)).obj 𝒪U
  /-- The subspace coefficient map into the pullback of the ambient coefficients. -/
  toPullback : 𝒪U ⟶ U.isOpenEmbedding.functor.op ⋙ 𝒪X
  /-- The counit-side mate identity. -/
  counit_eq :
    Functor.whiskerRight
        (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) 𝒪X =
      toPushforward ≫ (Opens.map (inclusion U)).op.whiskerLeft toPullback
  /-- The unit-side mate identity. -/
  unit_eq :
    toPullback ≫ U.isOpenEmbedding.functor.op.whiskerLeft toPushforward ≫
        Functor.whiskerRight
          (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit) 𝒪U =
      𝟙 𝒪U

namespace RingMapMate

variable {U : Opens X} {𝒪U : (space U).Presheaf RingCat.{w}}
  {𝒪X : X.Presheaf RingCat.{w}}

end RingMapMate

/-- The explicit restriction of presheaves of modules to an open subspace, obtained by
precomposition with the ambient-image functor and restriction of scalars along the open-map
pullback comparison. -/
noncomputable def restriction
    (U : Opens X) (𝒪 : X.Presheaf RingCat.{w}) :
    PresheafOfModules 𝒪 ⥤
      PresheafOfModules ((TopCat.Presheaf.pullback RingCat (inclusion U)).obj 𝒪) :=
  PresheafOfModules.pushforward
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪).hom

/-! ### Commutative-ring coefficients -/

namespace CommRing

/-- Restriction of modules over a commutative-ring presheaf to an open subspace.

The scalar presheaf on the subspace is the underlying ring presheaf of the commutative-ring
pullback.  The coefficient comparison
`TopCat.Presheaf.ringPresheafOfCommPullbackIso` relates this scalar presheaf to the
`RingCat` pullback used by the generic explicit restriction model. -/
noncomputable abbrev restriction
    (U : Opens X) (𝒪 : X.Presheaf CommRingCat.{w}) :
    PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm 𝒪) ⥤
      PresheafOfModules
        (CategoryTheory.Presheaf.ringPresheafOfComm
          ((TopCat.Presheaf.pullback CommRingCat (inclusion U)).obj 𝒪)) :=
  PresheafOfModules.pullback
    (TopCat.Presheaf.commRingPresheafPullbackUnit (inclusion U) 𝒪)

end CommRing

end PresheafOfModules.OpenSubset.ExtensionByZero

end ModuleAdjunction
