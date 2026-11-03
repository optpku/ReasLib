/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory TopologicalSpace

universe u

/- Lemma 75.14.5 (1): on an algebraic space representable by an affine scheme, an
`m`-pseudo-coherent object of `DerivedQCoh` whose cohomology is supported on `T`
from degree `m - r + 1` onward has a perfect approximation through degree `m` when
`X \ T` is a union of `r` affine opens. -/

/- Lemma 75.14.5 (2): approximation by perfect complexes holds on every algebraic
space representable by an affine scheme. -/

