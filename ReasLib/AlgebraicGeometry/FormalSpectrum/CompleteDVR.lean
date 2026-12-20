/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages

/-!
# Formal spectra of complete discrete valuation rings

The formal spectrum of a complete discrete valuation ring `R` over a scheme `S`
is the fppf sheaf associated to the Yoneda colimit of the affine thickenings
`Spec(R ⧸ m_R^{n+1})`: a `T`-point is a morphism `T ⟶ Spec(R)` over `S` that
fppf-locally factors through some infinitesimal neighbourhood of the closed
point. An extension of complete discrete valuation rings induces a morphism of
these sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A morphism `T ⟶ Spec(R)` over `S` fppf-locally factors through some
infinitesimal neighbourhood `Spec(R ⧸ m_R^{n+1})`. -/
def fppfLocallyFactorsThroughDvrStage (R : Type u) [CommRing R] [IsLocalRing R]
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    (f : T ⟶ Over.mk structureHom) : Prop :=
  ∃ (ι : Type u) (cover : ι → Over S) (π : (i : ι) → cover i ⟶ T),
    Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S T ∧
      ∀ i, ∃ n, ∃ g : cover i ⟶ powerStage structureHom (maximalIdeal R) n,
        g ≫ powerStageToSpec structureHom (maximalIdeal R) n = π i ≫ f

/-- A morphism locally factors through a maximal-ideal power stage precisely when it
admits an fppf covering on which such factorizations exist. -/
theorem fppfLocallyFactorsThroughDvrStage_iff (R : Type u) [CommRing R] [IsLocalRing R]
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    (f : T ⟶ Over.mk structureHom) :
    fppfLocallyFactorsThroughDvrStage R structureHom f ↔
      ∃ (ι : Type u) (cover : ι → Over S) (π : (i : ι) → cover i ⟶ T),
        Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S T ∧
          ∀ i, ∃ n, ∃ g : cover i ⟶ powerStage structureHom (maximalIdeal R) n,
            g ≫ powerStageToSpec structureHom (maximalIdeal R) n = π i ≫ f :=
  Iff.rfl

/-- The morphism `Spec(R') ⟶ Spec(R)` over `S` induced by an algebra map. -/
def specOverMap (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) ⟶
      Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R R'))) rfl

/-- The underlying scheme morphism of `specOverMap` is `Spec.map` of the algebra
map. -/
theorem specOverMap_left (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    (specOverMap R R' structureHom).left =
      Spec.map (CommRingCat.ofHom (algebraMap R R')) :=
  rfl

end AlgebraicGeometry.FormalAlgebraicSpace
