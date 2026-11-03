/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries
import StacksCheckRecall

@[expose] public section

open TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 53.3.3: if a proper scheme of topological dimension at most one over a field has a
linear series of degree `d` and dimension `r`, then it has one of degree `d` and dimension `s`
for every `s ≤ r`. -/

