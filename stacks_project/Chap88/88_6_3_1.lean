/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Presentation.Basic
import ReasLib.Algebra.Module.Presentation.Relations
import StacksCheckRecall

@[expose] public section

universe u v w₀ w₁

/- 88.6.3.1: after choosing generators `g j` of `J` and generators `k i` of the
syzygy module of those generators, the composition-zero identity is
`∑ j, k i j * g j = 0` in `P` for each relation index `i`. This is the
linear-relation law of a module presentation: each relation coefficient vector
evaluates to zero on the generator family. -/

