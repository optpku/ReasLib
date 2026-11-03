/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Simple modules

The primitive owner is Mathlib's `IsSimpleModule`.  This leaf exposes the
source-friendly lattice formulation as a reusable bridge without introducing
a second predicate or a chapter dependency.

@stack 00J1
-/

universe u v

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/- Proof strategy: rewrite with `isSimpleModule_iff`, then apply
`isSimpleOrder_iff` and `Submodule.nontrivial_iff`. -/
