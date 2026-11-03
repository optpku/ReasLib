/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.FormalFibers
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

/- Remark 51.11.7 (1): if `A` is universally catenary, the cutoff is strictly
above `n`, and every formal fiber of every local ring of `A` satisfies `(S_n)`,
then local cohomology supported on `V(I)` is finite in every degree at most `n`. -/

/- Remark 51.11.7 (2): if the cutoff is realized by `s` and every formal fiber
of every local ring of `A` satisfies `(S_{s - 1})`, then local cohomology
supported on `V(I)` is not finite in degree `s`. -/

