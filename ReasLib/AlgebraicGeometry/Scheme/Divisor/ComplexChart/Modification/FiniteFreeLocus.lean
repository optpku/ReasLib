/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Cohomology.FiniteFreeLocus

/-!
# Finite-free cohomology loci and divisor chart modifications

This module re-exports divisor complex chart modifications and the finite-free
cohomology locus of a perfect derived module. For a ringed space with local stalk
rings, the latter gives the open locus where the cohomology stalks are finite free
and its characterization as a maximal open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
