/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Basis
import StacksCheckRecall

@[expose] public section

open TopologicalSpace

universe u

/- Lemma 25.11.4 (01H7): under the source's explicit quasi-compactness hypotheses there is a
basis-valued open hypercovering whose index type is finite in every simplicial degree. -/

/- The reusable owner packages the canonical ambient assumptions as Mathlib typeclasses. -/

/- Degree `0` is the initial finite cover; every successor cover has a finite matching-index
fiber, including the pairwise cover in degree `1`. -/

