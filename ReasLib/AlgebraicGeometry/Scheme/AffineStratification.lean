/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.LocallyFinite
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.Topology.Stratification.Indexed

/-!
# Affine stratifications

Affine stratifications are locally finite ordered locally closed stratifications whose reduced
strata and canonical immersions into the ambient scheme are affine. Finite affine stratifications
add a finite index order, which determines the affine stratification number of a nonempty
quasi-compact quasi-separated scheme.
-/

@[expose] public section

open Set TopologicalSpace

universe u v w

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- An affine stratification is a locally finite indexed stratification by nonempty subsets
whose canonical reduced stratum schemes and canonical immersions into the ambient scheme are
affine. -/
class IsAffineStratification {I : Type v} [PartialOrder I] (strata : I → Set X) : Prop
    extends IsStratification strata where
  /-- The family of strata is locally finite. -/
  locallyFinite : LocallyFinite strata
  /-- Every indexed stratum is nonempty. -/
  strata_nonempty (i : I) : (strata i).Nonempty
  /-- Every canonical reduced stratum scheme is affine. -/
  stratum_isAffine (i : I) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, toIsStratification.locallyClosed i⟩)
  /-- Every canonical immersion of a reduced stratum into the ambient scheme is affine. -/
  stratum_ι_isAffineHom (i : I) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, toIsStratification.locallyClosed i⟩)

namespace IsAffineStratification

variable {I : Type v} [PartialOrder I] {strata : I → Set X}

end IsAffineStratification

/-- A finite affine stratification of a scheme is a finite ordered locally closed stratification
with nonempty strata such that every reduced stratum and its canonical immersion are affine. -/
structure FiniteAffineStratification (X : Scheme.{u}) extends FiniteStratification.{u, v} X where
  /-- Every stratum is nonempty. -/
  strata_nonempty (i : index) : (strata i).Nonempty
  /-- Every canonical reduced stratum scheme is affine. -/
  stratum_isAffine (i : index) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, isStratification.locallyClosed i⟩)
  /-- Every canonical immersion of a reduced stratum into the ambient scheme is affine. -/
  stratum_ι_isAffineHom (i : index) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, isStratification.locallyClosed i⟩)

namespace FiniteAffineStratification

variable {X : Scheme.{u}}

/-- Construct a finite affine stratification from a finite ordered family satisfying its
topological and affine conditions. -/
def ofStrata {I : Type v} [Finite I] [PartialOrder I] (strata : I → Set X)
    (hstrata : IsStratification strata) (h_nonempty : ∀ i, (strata i).Nonempty)
    (h_affine : ∀ i, IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, hstrata.locallyClosed i⟩))
    (h_affineHom : ∀ i, IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, hstrata.locallyClosed i⟩)) :
    FiniteAffineStratification X where
  toFiniteStratification := FiniteStratification.ofStrata strata hstrata
  strata_nonempty := h_nonempty
  stratum_isAffine := h_affine
  stratum_ι_isAffineHom := h_affineHom

/-- The Krull dimension of the explicitly stored finite index order. -/
noncomputable def indexDimension (S : FiniteAffineStratification.{u, v} X) : WithBot ℕ∞ :=
  @Order.krullDim S.index S.instPartialOrder.toPreorder

/-- Order isomorphisms from the explicitly stored index order to `Fin (n + 1)`. -/
abbrev FinIndexOrderIso (S : FiniteAffineStratification.{u, v} X) (n : ℕ) :=
  @OrderIso S.index (Fin (n + 1)) S.instPartialOrder.toLE inferInstance

/-- `HasLength X n` means that `X` has a finite affine stratification whose index order has
Krull dimension `n`. -/
def HasLength (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ S : FiniteAffineStratification.{u, 0} X,
    indexDimension S = (n : WithBot ℕ∞)

/-- `HasFinIndex X n` means that `X` has a finite affine stratification whose stored index order
is order-isomorphic to `Fin (n + 1)`. -/
def HasFinIndex (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ S : FiniteAffineStratification.{u, 0} X,
    Nonempty (FinIndexOrderIso S n)

/-- The affine stratification number is the least attainable length of a finite affine
stratification. -/
noncomputable def number (X : Scheme.{u}) [Nonempty X] [CompactSpace X]
    [QuasiSeparatedSpace X] : ℕ :=
  sInf {n | HasLength X n}

end FiniteAffineStratification

end AlgebraicGeometry.Scheme
