/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
import StacksCheckRecall

@[expose] public section

/-!
# Embedded Associated Primes

This source-facing entry recalls the shared module and ring APIs for embedded
associated primes.

@stack 02M5
-/

-- Definition 10.67.1, tag `02M5`: the embedded associated primes of a module
-- are its nonminimal associated primes.
@[stacks 02M5]
#check @embeddedAssociatedPrimes

-- Definition 10.67.1, tag `02M5`, ring specialization: embedded primes of a
-- ring are its embedded associated primes as a module over itself.
@[stacks 02M5 "embedded primes of a ring"]
#check @embeddedPrimes

