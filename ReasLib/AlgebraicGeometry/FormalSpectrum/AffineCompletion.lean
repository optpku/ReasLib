/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.RingTheory.AdicCompletion.Topology

/-!
# Affine formal completions along a closed subset

The functor-of-points completion of an affine scheme along a closed subset,
its quotient-power comparison, and the resulting formal-completion properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The closed subset `V(I) ⊆ Spec(A)`. -/
def zeroLocusCloseds {A : Type u} [CommRing A] (I : Ideal A) :
    Closeds (Spec (.of A)) where
  carrier := PrimeSpectrum.zeroLocus (I : Set A)
  isClosed' := PrimeSpectrum.isClosed_zeroLocus (I : Set A)

/-- A Yoneda section maps into a specified subset of `Spec(A)`. -/
def mapsInto {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Set (Spec (.of A)))
    {U : (Over S)ᵒᵖ} (x : (yoneda.obj (Over.mk structureHom)).obj U) : Prop :=
  Set.range (x : unop U ⟶ Over.mk structureHom).left ⊆ T

/-- A Yoneda section whose image lands in a closed subset. -/
abbrev affineCompletionAlongObj {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    (U : (Over S)ᵒᵖ) :=
  { x : (yoneda.obj (Over.mk structureHom)).obj U // mapsInto structureHom T x }

/-- The fppf sheafification of the quotient-power presheaf colimit. -/
def spfAdicCompletionSheaf {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).obj
    (spfAdicCompletion structureHom I)

/-- The canonical structure morphism of the spectrum of the completed ring. -/
def completionStructureHom {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    Spec (.of (AdicCompletion.WithLimitTopology I)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion.WithLimitTopology I))) ≫
    structureHom

/-- A weak-ideal quotient of the completed ring maps to the original affine scheme
via the completion algebra map followed by the quotient map. -/
def completedStageToSpec {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) :
    stage (AdicCompletion.WithLimitTopology I) (completionStructureHom structureHom I) J ⟶
      Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk J.ideal).comp (algebraMap A (AdicCompletion.WithLimitTopology I)))))
    ((congrArg (fun affineHom ↦ affineHom ≫ structureHom)
      (Spec.map_comp (CommRingCat.ofHom (algebraMap A (AdicCompletion.WithLimitTopology I)))
        (CommRingCat.ofHom (Ideal.Quotient.mk J.ideal)))).trans
      (Category.assoc _ _ structureHom))

end AlgebraicGeometry.AffineFormalAlgebraicSpace
