/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.CohomologyStabilization
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

open Scheme Scheme.ModuleDerived.DerivedCompletion

/- Theorem 52.11.2: cohomology stabilizes uniformly on sufficiently small neighborhoods
of the closed fiber under the stated vanishing and depth conditions. -/

/- Theorem 52.11.2 (finiteness): under the additional depth condition on the closed
fiber, the stabilized cohomology groups are finite over the local ring. -/

end AlgebraicGeometry.PuncturedSpectrum
