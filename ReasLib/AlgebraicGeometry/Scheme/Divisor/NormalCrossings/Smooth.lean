/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings.EtaleLocal
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Normal crossings divisors and smooth morphisms

This module re-exports ideal-sheaf pullback for effective Cartier divisors and the
étale-local description of normal crossings divisors by strict normal crossings on
pointed étale neighbourhoods. It also re-exports the theory of smooth morphisms of schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsStrictNormalCrossingsDivisor

end AlgebraicGeometry.IsStrictNormalCrossingsDivisor

namespace AlgebraicGeometry.IsNormalCrossingsDivisor

end AlgebraicGeometry.IsNormalCrossingsDivisor
