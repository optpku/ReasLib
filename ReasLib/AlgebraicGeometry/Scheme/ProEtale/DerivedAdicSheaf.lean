/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.Topology.Constructible
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedCompletion
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.Topology.Stratification.Partition

/-!
# Derived adic lisse and constructible objects

This file defines the local derived-isomorphism, adic lisse, and adic
constructible predicates for complexes of sheaves on the small pro-étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

namespace Derived

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]
variable [Abelian (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [∀ U : X.ProEt, Abelian (Sheaf ((topology X).over U) (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [∀ U : X.ProEt, HasDerivedCategory (Sheaf ((topology X).over U) (ModuleCat.{w} Λ))]
variable [∀ U : X.ProEt, ((topology X).overPullback (ModuleCat.{w} Λ) U).Additive]
variable [∀ U : X.ProEt, PreservesFiniteLimits ((topology X).overPullback (ModuleCat.{w} Λ) U)]
variable [∀ U : X.ProEt, PreservesFiniteColimits ((topology X).overPullback (ModuleCat.{w} Λ) U)]
variable [HasTerminal X.ProEt]

/-- Derived restriction of an object to the slice site over a pro-étale object. -/
abbrev derivedSlice
    (K : DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))) (U : X.ProEt) :
    DerivedCategory (Sheaf ((topology X).over U) (ModuleCat.{w} Λ)) :=
  ((topology X).overPullback (ModuleCat.{w} Λ) U).mapDerivedCategory.obj K

/-- Two derived objects are locally isomorphic when a cover of the terminal object
has slicewise derived isomorphisms. -/
class IsLocallyIsomorphic
    (K L : DerivedCategory (Sheaf (topology X) (ModuleCat.{w} Λ))) : Prop where
  /-- A cover of the terminal object has slicewise derived isomorphisms. -/
  existsCover :
    ∃ T : (topology X).Cover (⊤_ X.ProEt),
      ∀ i : T.Arrow, Nonempty (derivedSlice K i.Y ≅ derivedSlice L i.Y)

variable (I : Ideal Λ)

section Lisse

variable [IsNoetherianRing Λ]

end Lisse

variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (topology Y) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((topology Y).over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}}, Abelian (Sheaf (topology Y) (ModuleCat.{w} Λ))]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  Abelian (Sheaf ((topology Y).over U) (ModuleCat.{w} Λ))]
variable [∀ {Y : Scheme.{u}}, HasDerivedCategory (Sheaf (topology Y) (ModuleCat.{w} Λ))]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasDerivedCategory (Sheaf ((topology Y).over U) (ModuleCat.{w} Λ))]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  ((topology Y).overPullback (ModuleCat.{w} Λ) U).Additive]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  PreservesFiniteLimits ((topology Y).overPullback (ModuleCat.{w} Λ) U)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  PreservesFiniteColimits ((topology Y).overPullback (ModuleCat.{w} Λ) U)]
variable [∀ {Y : Scheme.{u}}, HasTerminal Y.ProEt]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
  (baseChange f).op.HasLeftKanExtension P]

variable [IsNoetherianRing Λ]

end Derived

end AlgebraicGeometry.Scheme.ProEt
