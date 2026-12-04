/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.LocallyFree

/-!
# Bounded locally free complexes on divisor chart modifications

This module re-exports the categories of bounded and bounded-above cochain complexes
and the interface for finite locally free representatives on modified divisor
complex charts. The latter concerns locally bounded representatives under derived
pullback and derived ideal-sheaf eta.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.IdealSheaf

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
