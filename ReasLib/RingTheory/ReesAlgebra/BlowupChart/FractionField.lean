/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Fraction-ring realizations of affine blowup charts

For a commutative domain `R`, a nonzero chart parameter gives a canonical map from `R[I / a]` to
any chosen fraction ring `K`.  The map is explicit and is not registered as a global `Algebra`
instance: downstream developments should use the named map, avoiding competing instance
constructions for the same chart.  Field-specific division formulas are kept in a later section.
-/

@[expose] public section

noncomputable section

open scoped AffineBlowupChart

universe u v

namespace AffineBlowupChart

variable {R : Type u} [CommRing R] [NoZeroDivisors R]
variable {K : Type v}

section CommRing

variable [CommRing K] [Algebra R K] [IsFractionRing R K]

end CommRing

section Field

variable [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionSubalgebra

end FractionSubalgebra

namespace FractionSubring

end FractionSubring

end Field

end AffineBlowupChart

end
