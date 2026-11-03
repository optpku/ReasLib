/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.Canonical.Cosimplicial
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct TensorProduct.Right

universe u

/- Lemma 35.3.3: the cosimplicial module associated to the canonical descent
datum on `M ⊗[R] A` is canonically isomorphic to `(A/R)• ⊗[R] M`. -/

