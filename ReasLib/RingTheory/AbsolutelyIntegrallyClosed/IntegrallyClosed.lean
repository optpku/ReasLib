/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed.Localization

@[expose] public section

/-!
# Descent of absolute integral closedness

The primary theorem is stated for an arbitrary integrally closed embedding. The
fraction-ring criteria are consequences at the natural `IsFractionRing` layer and
for Mathlib's canonical `FractionRing` model.

@stack 0DCP
@stack 0DCQ
-/

universe u v

namespace IsIntegrallyClosedIn

-- Proof strategy: take a root in `B` using `IsAbsolutelyIntegrallyClosed.exists_root`, descend
-- its integral value via `IsIntegrallyClosedIn.algebraMap_eq_of_integral`, transport the root
-- equation by injectivity, and apply `IsAbsolutelyIntegrallyClosed.of_exists_root`.

end IsIntegrallyClosedIn

namespace IsAbsolutelyIntegrallyClosed

-- Proof strategy: prove both directions with
-- `IsIntegrallyClosedIn.isAbsolutelyIntegrallyClosed` and the fraction-field root criterion,
-- transporting polynomials along `IsFractionRing`.

-- Proof strategy: specialize `iff_isAlgClosed_of_isFractionRing` to the canonical
-- `FractionRing` algebra and its `IsIntegrallyClosedIn` instance.

end IsAbsolutelyIntegrallyClosed
