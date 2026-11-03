/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.PrimeAvoidance
import StacksCheckRecall

@[expose] public section

universe u v

open scoped Pointwise

/-!
# Lemma 10.15.3
@stack 0EHL

The finite-family coset avoidance statement is retained as a source-facing bridge.  The finite
prime-union criterion used by its induction is owned by `Ideal.subset_union_prime`.
-/

/- Lemma 10.15.3: a translate of a coset can avoid a finite family of prime ideals. -/

@[stacks 0EHL "finite prime-union owner"]
#check @Ideal.subset_union_prime
