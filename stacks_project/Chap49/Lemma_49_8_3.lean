/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DedekindDifferent.Comparison
import StacksCheckRecall

@[expose] public section

open scoped Algebra.DualModule Algebra.TensorProduct.Right TensorProduct TensorProduct.Right

universe u

/- Lemma 49.8.3: if the Dedekind different of `A → B` is defined and `A → B`
is flat, then the canonical comparison sends `1` to the trace element, and
the Dedekind different is characterized by the trace-element span. -/

