/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.TStructure Functor.RightDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.3.4 (1): upper truncation induces an isomorphism on derived cohomology in
degrees at most the truncation bound. -/

/- Lemma 36.3.4 (2): lower truncation at `b - N + 1` induces an isomorphism on derived
cohomology in degrees at least `b`. -/

/- Lemma 36.3.4 (3): cohomology supported on `[a, b]` is sent to cohomology supported on
`[a, b + N - 1]`. -/

end AlgebraicGeometry.Scheme.DerivedQCoh

end
