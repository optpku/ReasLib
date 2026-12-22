/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Exact inverse image under a change of topology

Let a ring presheaf be a sheaf for two Grothendieck topologies on the same
category. When the identity gives a continuous functor and the target admits
the required sheafification, `AlgebraicGeometry.StandardTopology.Big.topologyChange_modulePullback_exact`
shows that module inverse image along the identity map of the ring presheaf is
exact, assuming the relevant pullback adjoints exist. On presheaves the pullback
is isomorphic to the identity, so on sheaves the construction amounts to
forgetting the source sheaf condition and sheafifying for the target topology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u uC vC w z

namespace SheafOfModules

namespace DerivedAdeq

end DerivedAdeq

end SheafOfModules

namespace AlgebraicGeometry.StandardTopology.Big

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a fixed category and ring presheaf, topology-change inverse image is exact. -/
theorem topologyChange_modulePullback_exact
    {C : Type uC} [Category.{vC} C]
    (J K : GrothendieckTopology C) (R : Cᵒᵖ ⥤ RingCat.{w})
    (hJ : Presheaf.IsSheaf J R) (hK : Presheaf.IsSheaf K R)
    [(𝟭 C).IsContinuous J K]
    [HasSheafify K AddCommGrpCat.{z}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (α : (⟨R, hJ⟩ : Sheaf J RingCat.{w}) ⟶
      ((𝟭 C).sheafPushforwardContinuous RingCat.{w} J K).obj ⟨R, hK⟩)
    (hα : α.hom = 𝟙 R)
    [(PresheafOfModules.pushforward.{z} α.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward.{z} α).IsRightAdjoint] :
    exactFunctor _ _ (SheafOfModules.pullback.{z} α) := by
  letI : CategoryTheory.Limits.PreservesFiniteLimits
      (𝟭 (PresheafOfModules.{z} R)) := by
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0}
        (𝟭 (PresheafOfModules.{z} R)) :=
      CategoryTheory.Limits.id_preservesLimitsOfSize
    exact CategoryTheory.Limits.PreservesLimitsOfSize0.preservesFiniteLimits _
  letI : Presheaf.IsLocallyInjective K (𝟙 R) :=
    Presheaf.isLocallyInjective_of_injective K (𝟙 R) (fun _ ↦ Function.injective_id)
  letI : Presheaf.IsLocallySurjective K (𝟙 R) :=
    Presheaf.isLocallySurjective_of_surjective K (𝟙 R) (fun _ ↦ Function.surjective_id)
  letI : CategoryTheory.Limits.PreservesFiniteLimits
      (SheafOfModules.forget.{z} (⟨R, hJ⟩ : Sheaf J RingCat.{w})) :=
    SheafOfModules.Finite.forgetPreservesFiniteLimits _
  let e : PresheafOfModules.pushforward.{z} α.hom ≅
      𝟭 (PresheafOfModules.{z} R) := by
    rw [hα]
    exact PresheafOfModules.pushforwardId R
  letI : CategoryTheory.Limits.PreservesFiniteLimits
      (PresheafOfModules.pullback.{z} α.hom) :=
    CategoryTheory.Limits.preservesFiniteLimits_of_natIso
      ((PresheafOfModules.pullbackPushforwardAdjunction α.hom).leftAdjointIdIso e).symm
  letI : CategoryTheory.Limits.PreservesFiniteLimits
      (PresheafOfModules.pullback.{z} α.hom ⋙
        PresheafOfModules.sheafification.{z}
          (R := (⟨R, hK⟩ : Sheaf K RingCat.{w})) (𝟙 R)) :=
    CategoryTheory.Limits.comp_preservesFiniteLimits _ _
  constructor
  · letI : CategoryTheory.Limits.PreservesFiniteLimits
        (SheafOfModules.forget.{z} (⟨R, hJ⟩ : Sheaf J RingCat.{w}) ⋙
          PresheafOfModules.pullback.{z} α.hom ⋙
            PresheafOfModules.sheafification.{z}
              (R := (⟨R, hK⟩ : Sheaf K RingCat.{w})) (𝟙 R)) :=
      CategoryTheory.Limits.comp_preservesFiniteLimits _ _
    exact CategoryTheory.Limits.preservesFiniteLimits_of_natIso
      (SheafOfModules.pullbackIso α).symm
  · change CategoryTheory.Limits.PreservesFiniteColimits (SheafOfModules.pullback α)
    infer_instance

end AlgebraicGeometry.StandardTopology.Big

namespace SheafOfModules.DerivedAdeq

end SheafOfModules.DerivedAdeq

end
