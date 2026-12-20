/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Ring.Subring.Intersection
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.Localization.FractionRing.SubringPair
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite families of subrings with a common fraction field

This leaf owns the intersection and pairwise tensor comparison maps of a
finite nonempty family of subrings of a common field.  Scheme-theoretic
consequences of these maps live in the corresponding `Spec` leaf.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace FractionRing.SubringFamily

variable {K : Type u} [Field K]
variable {ι : Type v}

/-- The intersection of all component subrings of a family in a common ambient field. -/
def intersection (A : ι → Subring K) : Subring K :=
  sInf (Set.range A)

/-- The canonical inclusion of the family intersection into a component subring. -/
def toComponent (A : ι → Subring K) (i : ι) : intersection A →+* A i :=
  Subring.inclusion (sInf_le (Set.mem_range_self i))

/-- The family intersection acts on each component through the canonical inclusion. -/
instance instAlgebraIntersectionComponent (A : ι → Subring K) (i : ι) :
    Algebra (intersection A) (A i) :=
  (toComponent A i).toAlgebra

/-- The intersection-component-ambient inclusions form a scalar tower. -/
instance instIsScalarTowerIntersectionComponentAmbient (A : ι → Subring K) (i : ι) :
    IsScalarTower (intersection A) (A i) K :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The intersection of the pair of components indexed by `i` and `j`. -/
@[reducible]
def pairIntersection (A : ι → Subring K) (i j : ι) : Subring K :=
  A i ⊓ A j

/-- The pairwise tensor comparison map from two components of a family to the ambient field. -/
def pairTensorToAmbient (A : ι → Subring K) (i j : ι) :
    A i ⊗[pairIntersection A i j] A j →ₐ[pairIntersection A i j] K :=
  Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom (pairIntersection A i j) (A i) K)
    (IsScalarTower.toAlgHom (pairIntersection A i j) (A j) K)

/-- The condition that every component has Krull dimension one. -/
def componentsKrullDim_eq_one (A : ι → Subring K) : Prop :=
  ∀ i, ringKrullDim (A i) = 1

/-- The condition that every comparison between distinct component pairs is surjective. -/
def pairwiseTensorSurjective (A : ι → Subring K) : Prop :=
  ∀ i j, i ≠ j → Function.Surjective (pairTensorToAmbient A i j)

end FractionRing.SubringFamily
