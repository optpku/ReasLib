/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.DirectSum
import StacksCheckRecall

@[expose] public section

open scoped DirectSum TensorProduct Algebra.TensorProduct.Right

universe u v w x y z

/- Lemma 38.14.3: if the `S`-module `N` is `R`-linearly equivalent to a direct sum
of finite `R`-modules, then an exact associated prime of `N ⊗[R] M` remains proper
after adding the extension of the maximal ideal of `R` to `S`. -/

