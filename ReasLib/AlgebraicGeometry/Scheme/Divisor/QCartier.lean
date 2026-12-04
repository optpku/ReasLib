/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Weil

/-!
# Imports for divisors on varieties

This module re-exports schemes over a field and varieties, whose structure
morphisms are separated and of finite type and whose underlying schemes are integral.
It also brings the interfaces for Cartier divisors and principal Weil divisors into scope.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

open Scheme

end AlgebraicGeometry
