/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity.RegularSequence
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Intersection multiplicity and quotients by a scalar

This module re-exports tools for Serre intersection multiplicities, ideal stalks,
and Hilbert–Samuel multiplicities, including the multiplicity formula using Tor.
It also exposes Mathlib's module quotients by the image of scalar multiplication.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] (X : SchemeOverField k) [Variety X]
  [Scheme.Regular X.left] (V W : X.left.IdealSheafData)
  [IsIntegral V.subscheme] [IsIntegral W.subscheme]

end AlgebraicGeometry.Scheme.IdealSheafData
