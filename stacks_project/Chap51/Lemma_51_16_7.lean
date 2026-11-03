/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.Affineness
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

/- Lemma 51.16.7 (1): if `A` is an excellent normal local ring and the zero locus
of `I` has dimension at least one, then the local-cohomological dimension of `I`
is strictly less than `ringKrullDim A`. -/

/- Lemma 51.16.7 (2): if moreover `ringKrullDim A = 2`, then the complement
of the zero locus of `I` in `Spec A` is affine. -/

