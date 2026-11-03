/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.BaseChange
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct

universe u

/- Lemma 35.3.8: if `R → A` and `R → R'` are faithfully flat and every
module descent datum for `R' → R' ⊗[R] A` is effective, then every module
descent datum for `R → A` is effective. -/

