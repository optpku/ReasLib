/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.FreeLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.FiberCriterion.FreeNeighborhood

/-!
# Free loci and relative flatness

This module re-exports the free locus of a scheme module, the union of the open
subsets on which the module is free. Its imports also cover base change of
relative flatness loci and finite free neighborhoods in the setting of
finitely presented module sheaves and flatness on a scheme-theoretic fibre.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
