/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Derivation
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Differential imports for crystalline module sheaves

This module collects crystalline module sections, relative derivations, and
divided-power relative differentials. The divided-power differential module
is presented as a quotient of the ordinary relative differentials imposing
the identity `d(γₙ(x)) = γₙ₋₁(x) d(x)` for positive `n` and elements of
the divided-power ideal.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

universe u

end
