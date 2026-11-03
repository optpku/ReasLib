/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Stabilization.Finiteness
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 52.8.3: under the hypotheses of `exists_stabilizingIdeal`, assume that
for every `p ∈ V(I)` outside `V(J) ∩ V(I)`, and every
`q ∈ V(p) ∩ V(J) ∩ V(I)`, the localized depth plus quotient dimension is
strictly greater than `s`. The same ideal `J₀ ≤ J` retains the intersection,
refinement-stabilization, and power-annihilation properties and has finite
supported cohomology through degree `s`. -/

