/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Dimension

/-!
# Imports for divisor dimension and discrete valuation rings

This module brings together the discrete valuation ring API and the dimension-theoretic
imports for effective Cartier and prime divisors on locally Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.IdealSheafData
