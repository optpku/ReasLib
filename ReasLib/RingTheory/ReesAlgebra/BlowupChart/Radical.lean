/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Powers
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Radical criteria for affine blowup charts

This leaf owns the chart-level consequences of equality of radicals.  The
radical formulation is the reusable algebraic interface; the zero-locus
formulation is retained as a thin geometric bridge for source-facing uses.
-/

@[expose] public section

universe u

open PrimeSpectrum

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]

end AffineBlowupChart
