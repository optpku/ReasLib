/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFiber
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.25.1: if an integral `(s + 1)`-dimensional subvariety `W` of
`X × ℙ¹` dominates `ℙ¹`, then the intersections of an `r`-dimensional
subvariety `V` with the `s`-cycles `[W_a]_s`, `[W_b]_s` of two fibers of `W` are
rationally equivalent in degree `r + s - dim X` whenever both intersections are
proper (the printed `[W_a]_r` in the source is a typo; the proof uses 0B07). -/

