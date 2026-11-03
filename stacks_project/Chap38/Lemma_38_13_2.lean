/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Fiber
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

/- Lemma 38.13.2: for a finitely presented ring map `R → S` and a finitely presented
`S`-module `N` that is flat over `R`, a prime `q` over `p` is weakly associated to
`N ⊗[R] M` exactly when `p` is weakly associated to `M` and the canonical fiber prime
is associated to the canonical fiber module. -/

