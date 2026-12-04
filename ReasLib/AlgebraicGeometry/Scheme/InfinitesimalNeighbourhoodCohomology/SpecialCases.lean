/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Scheme-theoretic inputs for infinitesimal neighbourhood cohomology

This module re-exports infinitesimal neighbourhoods and sheaf cohomology together
with the APIs for varieties, normal schemes, and Cohen–Macaulay schemes. It also
exposes the relation between zero schemes of sections of invertible sheaves and
effective Cartier divisors, as well as rank for finite locally free sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology

end AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology
