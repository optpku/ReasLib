/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness across a relative effective Cartier divisor

This file owns the criterion extending flatness from the complement of a relative effective
Cartier divisor to the whole source.

-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open Scheme.Hom

variable {X S : Scheme.{u}}

namespace IsRelativeEffectiveCartierDivisor

end IsRelativeEffectiveCartierDivisor

end AlgebraicGeometry
