/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tails of directed systems

This leaf supplies the order-theoretic infrastructure shared by constructions
that restrict a directed system to `Set.Ici i0`.  The directed-order and
directed-system instances are canonical restrictions, so typeclass search can
recover them without rebuilding local instance proofs at every use site.
-/

@[expose] public section

universe u v

namespace Set.Ici

variable {I : Type u} [Preorder I]

/-- The tail above a specified index is canonically inhabited by that index. -/
@[stacks 00QV "direct-limit tail"]
instance nonempty (i0 : I) : Nonempty (Set.Ici i0) :=
  ⟨⟨i0, le_rfl⟩⟩

end Set.Ici

namespace Set.Ici

variable {I : Type u} [Preorder I]

/-- The preorder obtained by adjoining a separate copy of the upper tail `Set.Ici i0` to `I`.

The left copy is the original preorder.  A left index lies below a right-tail
index exactly when it lies below that tail index in `I`; there are no
right-to-left comparisons. -/
@[stacks 00YO "adjoined directed tail"]
structure Adjoin (i0 : I) where
  /-- The left original index or the right upper-tail index. -/
  val : Sum I (Set.Ici i0)

namespace Adjoin

/-- The adjoined tail is inhabited by the left copy of its anchor. -/
instance nonempty (i0 : I) : Nonempty (Adjoin i0) :=
  ⟨⟨Sum.inl i0⟩⟩

end Adjoin
end Set.Ici

namespace DirectedSystem

variable {I : Type u} [Preorder I]
variable {F : I → Type v}

end DirectedSystem
