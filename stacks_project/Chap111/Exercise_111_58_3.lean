/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Ideal.GoingUp

@[expose] public section

universe u v

/- Exercise 111.58.3: if `A` is local with maximal ideal `m` and `A → B` is a finite injective
ring map, then some prime ideal `q` of `B` satisfies `q.comap f = IsLocalRing.maximalIdeal A`. -/

