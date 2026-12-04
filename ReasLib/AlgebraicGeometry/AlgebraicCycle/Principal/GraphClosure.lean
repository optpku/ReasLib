/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.GraphClosure

/-!
# Projective-line graphs and cycles of closed subschemes

This module reexports the construction of a map to the relative projective
line from an invertible section on an open subscheme and the construction of
component cycles of closed subschemes weighted by generic stalk lengths.
It also gathers the principal Weil divisor and function-field norm interfaces.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RationalFunctionGraph

end AlgebraicGeometry.RationalFunctionGraph
