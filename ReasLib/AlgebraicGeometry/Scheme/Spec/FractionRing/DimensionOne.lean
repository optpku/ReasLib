/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Spec.FractionRing
public import ReasLib.RingTheory.Localization.FractionRing.SubringPair.DimensionOne

/-!
# Spectra of one-dimensional fraction-subring pairs

This file records the open-cover consequence of the dimension-one dichotomy
for two subrings of a common fraction field.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace FractionRing.SubringPair

variable {K : Type u} [Field K]

variable (P : FractionRing.SubringPair K)
variable [IsNoetherianRing P.left] [Finite (MaximalSpectrum P.left)]

section discreteValuation

variable [IsDiscreteValuationRing P.right]

end discreteValuation

variable [IsNoetherianRing P.right] [Finite (MaximalSpectrum P.right)]

end FractionRing.SubringPair
