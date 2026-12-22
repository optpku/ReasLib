/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.RingTheory.Topology.WeakIdealCompletion
public import Mathlib.Topology.Algebra.Ring.Ideal
public import ReasLib.RingTheory.Topology.WeakIdealCompletion.Map
public import ReasLib.Topology.Algebra.Ring.Taut
public import ReasLib.AlgebraicGeometry.FormalSpectrum.EtaleCompletion

/-!
# Quotient stages of weak-ideal completions
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalRing
open AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}} {A : Type u} [CommRing A] [TopologicalSpace A]
  [IsWeaklyAdmissibleRing A] (hA : Spec (.of A) ⟶ S)
  [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]

variable (A' : Type u) [CommRing A'] [Algebra A A']

/-- The affine scheme `Spec(A' ⧸ I A')` over `S`. -/
def quotientStage (I : WeakIdealOfDefinition A) : Over S :=
  Over.mk
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal.map (algebraMap A A')))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ hA)

/-- The underlying scheme of `quotientStage` is `Spec(A' ⧸ I A')`. -/
theorem quotientStage_left (I : WeakIdealOfDefinition A) :
    (quotientStage hA A' I).left =
      Spec (.of (A' ⧸ I.ideal.map (algebraMap A A'))) := rfl

/-- The canonical ring map `A ⧸ I → A' ⧸ I A'`. -/
def quotientStageRingHom (I : WeakIdealOfDefinition A) :
    A ⧸ I.ideal →+* A' ⧸ I.ideal.map (algebraMap A A') :=
  Ideal.quotientMap (I.ideal.map (algebraMap A A')) (algebraMap A A') Ideal.le_comap_map

/-- `quotientStageRingHom` is `Ideal.quotientMap` along `algebraMap A A'`. -/
theorem quotientStageRingHom_eq (I : WeakIdealOfDefinition A) :
    quotientStageRingHom A' I =
      Ideal.quotientMap (I.ideal.map (algebraMap A A')) (algebraMap A A')
        Ideal.le_comap_map := rfl

/-- The quotient comparison commutes with the structure morphisms to the base scheme. -/
theorem quotientStageMap_comm (I : WeakIdealOfDefinition A) :
    Spec.map (CommRingCat.ofHom (quotientStageRingHom A' I)) ≫
      (stage A hA I).hom = (quotientStage hA A' I).hom := by
  change Spec.map (CommRingCat.ofHom (quotientStageRingHom A' I)) ≫
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.ideal)) ≫ hA) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal.map (algebraMap A A')))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ hA
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    quotientStageRingHom, Ideal.quotientMap_comp_mk,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The affine comparison `Spec(A' ⧸ I A') ⟶ Spec(A ⧸ I)` over `S`. -/
def quotientStageMap (I : WeakIdealOfDefinition A) :
    quotientStage hA A' I ⟶ stage A hA I :=
  Over.homMk (Spec.map (CommRingCat.ofHom (quotientStageRingHom A' I)))
    (quotientStageMap_comm hA A' I)

/-- The underlying scheme morphism of `quotientStageMap` is `Spec.map` of
`quotientStageRingHom`. -/
theorem quotientStageMap_left (I : WeakIdealOfDefinition A) :
    (quotientStageMap hA A' I).left =
      Spec.map (CommRingCat.ofHom (quotientStageRingHom A' I)) := rfl

end AlgebraicGeometry.AffineFormalAlgebraicSpace
