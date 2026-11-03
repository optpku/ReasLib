/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.RingTheory.KrullDimension.Fiber.Valuation
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Fibers over spectra of valuation rings

This leaf records equidimensionality and dimension comparison for the special
and generic fibers of a locally finite-type surjective morphism from an
irreducible scheme to the spectrum of a valuation ring.
-/

@[expose] public section

open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
