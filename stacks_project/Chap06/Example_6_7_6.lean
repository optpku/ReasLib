/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Pointwise.DirectSum
import StacksCheckRecall

@[expose] public section
universe u v

noncomputable section

variable {X : TopCat.{u}}

section

variable (M : X → Type v) [∀ x, AddCommGroup (M x)]

/- Example 6.7.6 (1): on an infinite discrete space, the pointwise direct-sum presheaf
with constant fiber `ℤ` does not satisfy the sheaf condition.  This is the `ℤ` specialization of
the shared nontrivial-fiber theorem. -/
section

variable [DiscreteTopology X] [Infinite X]

end

/- Example 6.7.6 (2): if every open subset of `X` is quasi-compact, then the pointwise direct-sum
presheaf from Example 6.4.5 satisfies the sheaf condition. -/

end
