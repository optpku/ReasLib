/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import ReasLib.RingTheory.DividedPowers.Envelope.AdicCompletion
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Imports for weak initiality in crystalline thickenings

This module re-exports divided-power envelope diagrams, affine divided-power
thickenings, and completed crystalline objects. It also makes available
adic completion as an algebra, nilpotence, and multivariate polynomial rings
for constructing and comparing thickenings.
-/

@[expose] public section

open DividedPowers

universe u

namespace DividedPowerEnvelope

end DividedPowerEnvelope
