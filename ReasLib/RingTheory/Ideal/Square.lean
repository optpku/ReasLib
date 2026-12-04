/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Ideal products and powers

This module re-exports operations on ideals, including multiplication, powers such as the square
`I ^ 2`, and the rule that `x ^ n` belongs to `I ^ n` whenever `x` belongs to `I`.
It also re-exports lemmas about finite sums and products indexed by a `Finset`.
-/

@[expose] public section

universe u

namespace Ideal

end Ideal
