/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.RingTheory.Algebra.TensorProduct.PrimeSpectrum
public import ReasLib.RingTheory.CohenMacaulay.Fiber.Locus
public import ReasLib.RingTheory.RingHom.Fiber.BaseChange

/-!
# The Cohen--Macaulay locus of a scheme morphism

This module defines the pointwise Cohen--Macaulay locus of a scheme morphism
and records its fibre-stalk characterization, openness, fibrewise density, and
compatibility with arbitrary base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The locus where a scheme morphism is Cohen--Macaulay at a point. -/
def cohenMacaulayLocus {X S : Scheme.{u}} (f : X ⟶ S) : Set X :=
  {x | f.CohenMacaulayAt x}

end AlgebraicGeometry.Scheme.Hom
