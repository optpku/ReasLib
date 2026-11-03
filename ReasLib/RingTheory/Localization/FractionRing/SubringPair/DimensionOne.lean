/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import ReasLib.RingTheory.Localization.FractionRing.SubringPair

/-!
# One-dimensional fraction-subring pairs

This file records localization and tensor-product results for Noetherian
semilocal one-dimensional subrings of a common fraction field, including the
dichotomy when one component is a discrete valuation ring.
-/

@[expose] public section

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
