/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.DividedPowers.Scheme.Morphism
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Scheme pullbacks and divided power morphisms

This module re-exports scheme-theoretic pullbacks and closed immersions alongside
morphisms of divided power schemes. These morphisms induce maps on the closed
subschemes cut out by the divided power ideals, and the induced maps commute
with the canonical closed immersions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

@[expose] public section

universe u

namespace DividedPowerScheme.Pullback

end DividedPowerScheme.Pullback

namespace DividedPowerScheme

end DividedPowerScheme
