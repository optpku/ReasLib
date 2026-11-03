/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

@[expose] public section

/-!
# Integral Closures as Extensions of Discrete Valuation Rings

The normalization of a DVR in a faithfully represented field extension is a
DVR extension whenever the integral closure is again a DVR.

@stack 09E8
@stack 09E9
-/

universe u v

namespace IsExtensionOfDiscreteValuationRings

section IntegralClosure

variable {A : Type u} {L : Type v}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [Field L] [Algebra A L]

-- Proof strategy: use `faithfulSMul_iff_algebraMap_injective` for injectivity and the canonical
-- local-ring structure of the integral closure DVR; prove locality of the subtype algebra map by
-- pulling units back along the integral-closure inclusion.

-- Proof strategy: obtain `FaithfulSMul A L` from injectivity of the fraction-field tower
-- `A → FractionRing A → L`, then apply the canonical `ofIntegralClosure` instance explicitly.

end IntegralClosure

end IsExtensionOfDiscreteValuationRings

namespace integralClosure

section FractionFieldFinite

variable {A : Type u} {L : Type v}
variable [CommRing A] [Field L] [Algebra A L]

-- Proof strategy: apply `IsIntegralClosure.finite A (FractionRing A) L`; the DVR supplies
-- `IsIntegrallyClosed A` and `IsNoetherianRing A`, while `integralClosure A L` supplies the
-- canonical `IsIntegralClosure` structure.

end FractionFieldFinite

end integralClosure
