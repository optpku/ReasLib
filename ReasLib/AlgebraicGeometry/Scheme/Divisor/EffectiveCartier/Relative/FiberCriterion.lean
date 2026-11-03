/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber criteria for relative effective Cartier divisors

This file owns the local construction of a relative effective Cartier divisor from a Cartier
divisor in one fiber, together with the resulting global fiber criteria.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace IsRelativeEffectiveCartierDivisor

end IsRelativeEffectiveCartierDivisor
end AlgebraicGeometry
