/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Depth
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ENat

universe u v

/- Lemma 51.11.3 (1): for nested primes of an adic completion lying over nested primes of the
original ring, completion does not decrease the depth of the localized finite module. -/

/- Lemma 51.11.3 (2): the depth at the smaller prime plus the dimension of the localized
quotient at the larger prime is unchanged by adic completion. -/

