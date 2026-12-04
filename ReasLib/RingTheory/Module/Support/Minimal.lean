/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.SupportDim
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Regular
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Support
public import ReasLib.RingTheory.Module.Support.PrimeSpan

/-!
# Minimal points of module support

This module reexports the comparison of minimal support points with associated
primes, the prime-avoidance criterion for an ideal to contain an element acting
regularly on a module, and results bounding depth by support dimension. It also
reexports the prime-span module for localized modules.
-/

@[expose] public section

universe u v

namespace IsSMulRegular

end IsSMulRegular

namespace Module

end Module
