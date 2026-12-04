/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import ReasLib.RingTheory.RootsOfUnity.Power

/-!
# Roots of unity and power maps

This module re-exports the basic theory of roots of unity and the ReasLib power-map module.
The $n$-th roots of unity form a subgroup of the units. When a positive integer $m$
divides $n$, raising an $n$-th root to the power $n/m$ gives an $m$-th root.
-/

@[expose] public section

universe u

namespace integralClosure.TameRoots

end integralClosure.TameRoots
