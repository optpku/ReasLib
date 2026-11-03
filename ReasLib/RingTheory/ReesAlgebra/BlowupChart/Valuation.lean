/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.FractionField
public import ReasLib.RingTheory.RingHom.Fiber.Map
public import ReasLib.RingTheory.Valuation.Domination

/-!
# Valuation approximations by affine blowup charts

@stack 052M

This leaf owns the valuation-theoretic interface for affine blowup charts.  The
chart itself and its fraction-field realization remain the algebraic owners;
this file only packages the conditions and the directed-union statements used
when a valuation subring dominates a local domain.
-/

@[expose] public section

universe u v

namespace AffineBlowupChart.Valuation

variable {R : Type u} {K : Type v}
variable [CommRing R] [IsDomain R] [IsLocalRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

end AffineBlowupChart.Valuation
