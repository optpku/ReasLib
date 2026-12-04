/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineOpenCover
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes

/-!
# Affine open covers and approximation by perfect complexes

This module brings together covers by open subspaces represented by affine schemes and
the framework for approximating pseudo-coherent complexes by perfect complexes. The
approximation framework concerns complexes supported on closed subsets whose open
complement has quasi-compact inclusion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasPerfectApproximation

end HasPerfectApproximation

namespace HasApproximationByPerfectComplexes

end HasApproximationByPerfectComplexes

end AlgebraicGeometry.AlgebraicSpace
