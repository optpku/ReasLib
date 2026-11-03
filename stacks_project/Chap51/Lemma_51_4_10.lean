/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.QuotientBound
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 51.4.10: if the zero loci of a prime and a proper ideal in a Noetherian
local ring intersect only at the closed point, then the Krull dimension of the
quotient by the prime is at most the local-cohomological dimension of the ideal. -/

