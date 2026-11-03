/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PerfectApproximation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent

/-!
# Approximation by perfect complexes on algebraic spaces

Approximation by perfect complexes holds on an algebraic space when every closed
subset whose open-complement immersion is quasi-compact admits a uniform integer
after which supported pseudo-coherent objects of `DerivedQCoh` have perfect
approximations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasApproximationByPerfectComplexes

end HasApproximationByPerfectComplexes

end AlgebraicGeometry.AlgebraicSpace
