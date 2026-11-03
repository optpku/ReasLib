/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth.AssociatedPrime
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded

@[expose] public section

/-!
# Associated primes of Cohen--Macaulay modules

This leaf records the dimension identity used whenever an associated prime of a
Cohen--Macaulay module is compared with the support of the module.

@stack 0BUS
-/

open scoped ENat

universe u v

namespace Module.CohenMacaulay

end Module.CohenMacaulay
