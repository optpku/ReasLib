/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.UFD
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.StalkCriterion

/-!
# Effective Cartier divisors and unique factorization

This module brings together scheme properties, the ideal theory of unique
factorization domains, and the imports for studying effective Cartier
divisors through the stalks of their ideal sheaves on locally Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.IdealSheafData
