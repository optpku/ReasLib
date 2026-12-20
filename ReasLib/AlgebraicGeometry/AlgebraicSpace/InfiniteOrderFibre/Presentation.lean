/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Basic.Logic.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Presentation

/-!
# Affine line and Spec(K) modulo a ℤ-action

This module records the common base `Spec(ULift ℤ)`, the objects `Spec(K)` and `𝔸¹_K` over that
base, the action of an automorphism `σ` together with integer translation, and the two étale
equivalence relations presenting `Spec(K)/ℤ` and `𝔸¹_K/ℤ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AffineSpace
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre

/-- The common base scheme `S = Spec(ULift ℤ)`. -/
abbrev base : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- The spectrum of a characteristic-zero field `K`. -/
abbrev specK (K : Type u) [Field K] [CharZero K] : Scheme.{u} :=
  Spec (CommRingCat.of K)

/-- The affine line `𝔸¹_K`. -/
abbrev affineLine (K : Type u) [Field K] [CharZero K] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); specK K)

/-- The structure morphism `Spec(K) ⟶ Spec(ULift ℤ)` induced by `ULift ℤ → K`. -/
def specToBase (K : Type u) [Field K] [CharZero K] : specK K ⟶ base.{u} :=
  Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom))

/-- The scheme `Spec(K)` as an object over `Spec(ULift ℤ)`. -/
def specOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  Over.mk (specToBase K)

/-- The underlying scheme of `specOver K` is `Spec(K)`. -/
theorem specOver_left (K : Type u) [Field K] [CharZero K] :
    (specOver K).left = specK K := rfl

/-- The structure morphism of `specOver K` is `specToBase K`. -/
theorem specOver_hom (K : Type u) [Field K] [CharZero K] :
    (specOver K).hom = specToBase K := rfl

/-- The scheme `𝔸¹_K` as an object over `Spec(ULift ℤ)`. -/
def affineOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  Over.mk (affineLine K ↘ specK K ≫ specToBase K)

/-- The underlying scheme of `affineOver K` is the affine line over `K`. -/
theorem affineOver_left (K : Type u) [Field K] [CharZero K] :
    (affineOver K).left = affineLine K := rfl

/-- The structure morphism of `affineOver K` is the composite through `Spec(K)`. -/
theorem affineOver_hom (K : Type u) [Field K] [CharZero K] :
    (affineOver K).hom = affineLine K ↘ specK K ≫ specToBase K := rfl

/-- The affine-line projection `𝔸¹_K ⟶ Spec(K)` is compatible with the two structure morphisms
over `Spec(ULift ℤ)`. -/
theorem structureHom_w (K : Type u) [Field K] [CharZero K] :
    (affineLine K ↘ specK K) ≫ (specOver K).hom = (affineOver K).hom := rfl

/-- The structure morphism `𝔸¹_K ⟶ Spec(K)` as a morphism over `Spec(ULift ℤ)`. -/
def structureHom (K : Type u) [Field K] [CharZero K] :
    affineOver K ⟶ specOver K :=
  Over.homMk (affineLine K ↘ specK K) (structureHom_w K)

/-- The underlying scheme morphism of `structureHom K` is the affine-line projection. -/
theorem structureHom_left (K : Type u) [Field K] [CharZero K] :
    (structureHom K).left = affineLine K ↘ specK K := rfl

/-- The underlying scheme morphism of the `n`-th power of `σ`. -/
def specActLeft (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specK K ⟶ specK K :=
  Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom)

/-- The combined action on `𝔸¹_K`: apply `σ ^ n` to coefficients, then translate `t ↦ t + n`. -/
def affineActLeft (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineLine K ⟶ affineLine K :=
  AffineSpace.map (ULift.{u} (Fin 1)) (specActLeft K σ n) ≫ AffineLineQuotient.translateLeft K n

/-- The `n`-th summand of the relation on `Spec(K)` is a copy of `Spec(K)`. -/
def specRelationComponent (K : Type u) [Field K] [CharZero K] : ℤ → Over (base.{u}) :=
  fun _ ↦ specOver K

/-- The relation scheme `∐_{n : ℤ} Spec(K)` as an object over `Spec(ULift ℤ)`. -/
def specRelationOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  ∐ specRelationComponent K

/-- The `n`-th summand of the relation on `𝔸¹_K` is a copy of `𝔸¹_K`. -/
def affineRelationComponent (K : Type u) [Field K] [CharZero K] : ℤ → Over (base.{u}) :=
  fun _ ↦ affineOver K

/-- The relation scheme `∐_{n : ℤ} 𝔸¹_K` as an object over `Spec(ULift ℤ)`. -/
def affineRelationOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  ∐ affineRelationComponent K

/-- The coproduct of the structure maps `𝔸¹_K ⟶ Spec(K)` is a map of relation schemes. -/
def relationArrow (K : Type u) [Field K] [CharZero K] :
    affineRelationOver K ⟶ specRelationOver K :=
  Limits.Sigma.map fun _ : ℤ ↦ structureHom K

end AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre
