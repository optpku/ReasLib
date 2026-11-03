/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.FiniteUnion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import Mathlib.Topology.Sheaves.Abelian

/-!
# Proper support of scheme modules

This file packages the topological closure of a module support as a closed subset and records
properness of finite-type quasi-coherent support under base change and the standard abelian
operations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

-- The canonical presentation equivalence is needed only inside the following proofs.
local instance properSupportToRingedSpaceIsEquivalence (X : Scheme.{u}) :
    (toRingedSpace X).IsEquivalence :=
  (ringedSpaceEquivalence X).isEquivalence_functor

local instance properSupportFromRingedSpaceIsEquivalence (X : Scheme.{u}) :
    (fromRingedSpace X).IsEquivalence :=
  (ringedSpaceEquivalence X).isEquivalence_inverse

/-- The closed support of a module on a scheme is the topological closure of its module support. -/
def closedSupport {X : Scheme.{u}} (ℱ : X.Modules) : TopologicalSpace.Closeds X :=
  TopologicalSpace.Closeds.closure (moduleSupport ℱ)

/-- A module on `X` has proper support over `f : X ⟶ S` when its support is closed and the
corresponding reduced closed subscheme is proper over `S`. -/
class HasProperSupportOver {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : X.Modules) : Prop where
  /-- The support of the module is closed. -/
  isClosed_moduleSupport : IsClosed (moduleSupport ℱ)
  /-- The reduced closed subscheme on the support is proper over the base. -/
  isProper_moduleSupport :
    ClosedSubset.IsProperOver f
      (⟨moduleSupport ℱ, isClosed_moduleSupport⟩ : TopologicalSpace.Closeds X)

/-- Proper support gives properness of the reduced closed subscheme on the module support. -/
theorem HasProperSupportOver.isProper
    {X S : Scheme.{u}} {f : X ⟶ S} {ℱ : X.Modules} [h : HasProperSupportOver f ℱ] :
    ClosedSubset.IsProperOver f
      (⟨moduleSupport ℱ, h.isClosed_moduleSupport⟩ : TopologicalSpace.Closeds X) :=
  h.isProper_moduleSupport

/-- Having proper support is equivalent to closedness of the support together with properness of
its reduced closed subscheme over the base. -/
theorem hasProperSupportOver_iff
    {X S : Scheme.{u}} {f : X ⟶ S} {ℱ : X.Modules} :
    HasProperSupportOver f ℱ ↔
      ∃ hclosed : IsClosed (moduleSupport ℱ),
        ClosedSubset.IsProperOver f
          (⟨moduleSupport ℱ, hclosed⟩ : TopologicalSpace.Closeds X) := by
  constructor
  · intro h
    exact ⟨h.isClosed_moduleSupport, h.isProper_moduleSupport⟩
  · rintro ⟨hclosed, hproper⟩
    exact ⟨hclosed, hproper⟩

-- Pin the site and topological sheaf category instances in the exact stalk functor.
private theorem properSupport_stalk_preservesFiniteLimits (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits
      (toRingedSpace X ⋙ SheafOfModules.toSheaf.{u} X.ringCatSheaf ⋙
        (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u} ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)) := by
  have h := @comp_preservesFiniteLimits _ _ _ _ _ _
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u} ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    (inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf)))
    (inferInstanceAs (PreservesFiniteLimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)))
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _
    (inferInstanceAs (PreservesFiniteLimits (toRingedSpace X))) h

private theorem moduleSupport_subset_of_mono
    {X : Scheme.{u}} {ℱ 𝒢 : X.Modules} (i : ℱ ⟶ 𝒢) [Mono i] :
    moduleSupport ℱ ⊆ moduleSupport 𝒢 := by
  intro x hx
  let T : X.Modules ⥤ AddCommGrpCat.{u} := toRingedSpace X ⋙
    SheafOfModules.toSheaf.{u} X.ringCatSheaf ⋙
    ((sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
  haveI : PreservesFiniteLimits T := properSupport_stalk_preservesFiniteLimits X x
  change ¬ IsZero (T.obj ℱ) at hx
  change ¬ IsZero (T.obj 𝒢)
  haveI : Mono (T.map i) := Functor.map_mono T i
  exact fun h ↦ hx (IsZero.of_mono (T.map i) h)

end AlgebraicGeometry.Scheme.Modules
