/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.TameNormalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Imports for valuative tests in tame normalization

This module re-exports the tame-normalization imports and the affine-neighborhood
criterion for étaleness at a point. It also brings in discrete valuation rings
and local residue fields for working with the generic and closed points of the
spectrum of a discrete valuation ring.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X D : Scheme.{u}} [IsLocallyNoetherian X] (i : D ⟶ X)
variable  [Scheme.Regular D]

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
variable (t : Spec (CommRingCat.of R) ⟶ X)

end AlgebraicGeometry.Scheme.FiniteEtale
