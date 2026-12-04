/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Module

/-!
# Non-zero-divisors and associated graded modules

This module re-exports Mathlib's theory of non-zero-divisors and definitions for
Noetherian rings and modules. It also re-exports the associated graded module of the
filtration by powers of an ideal `I`, whose degree-`n` piece is
`I ^ n M / I ^ (n + 1) M` and carries the homogeneous action of `gr_I(R)`.
-/

@[expose] public section

universe u

open IsLocalRing

namespace Ideal.AssociatedGraded

end Ideal.AssociatedGraded
