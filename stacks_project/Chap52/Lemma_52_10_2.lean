/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap52.Situation_52_10_1
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation

open CategoryTheory

universe u v

/- Lemma 52.10.2: if `p ≤ q`, with `p ∉ V(I)` and `q ∈ T`, and no prime of
`V(I) \ T` lies between them, then the depth of `M` localized at `p` is greater than `s`. -/

