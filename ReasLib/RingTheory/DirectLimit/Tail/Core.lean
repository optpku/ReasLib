/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Order.DirectLimit.Tail
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Core comparisons for tails of directed ring direct limits

This leaf owns the canonical maps between a directed ring direct limit and
the direct limit of a prescribed tail.  The noncanonical common-upper-bound
choice is kept in `Internal`; public users use the comparison maps and their
computation laws.
-/

@[expose] public section

universe u v

noncomputable section

namespace Ring.DirectLimit

namespace Tail

variable {I : Type u} [Preorder I]
variable {G : I → Type v} [∀ i, CommRing (G i)]

namespace Internal

/-- A selected common upper bound, viewed as a stage in the tail above `i0`.
This implementation choice is internal; public users interact through the
canonical direct-limit comparison maps. -/
noncomputable def upperBound [IsDirectedOrder I] (i0 i : I) : Set.Ici i0 :=
  ⟨(exists_ge_ge i i0).choose, (exists_ge_ge i i0).choose_spec.2⟩

end Internal

/-- The canonical map from the direct limit of the tail above `i0` to the
direct limit of the full system. -/
@[stacks 00QV "direct-limit tail"]
noncomputable def toFull
    (f : ∀ i j, i ≤ j → G i →+* G j) (i0 : I) :
    Ring.DirectLimit (fun j : Set.Ici i0 ↦ G j.1)
        (fun j k h ↦ f j.1 k.1 h) →+*
      Ring.DirectLimit G (fun i j h ↦ f i j h) :=
  Ring.DirectLimit.lift
    (fun j : Set.Ici i0 ↦ G j.1)
    (fun j k h ↦ f j.1 k.1 h)
    (Ring.DirectLimit G (fun i j h ↦ f i j h))
    (fun j ↦ Ring.DirectLimit.of G (fun i j h ↦ f i j h) j.1)
    (fun j k hjk x ↦
      Ring.DirectLimit.of_f
        (G := G) (f := fun i j h ↦ f i j h)
        (i := j.1) (j := k.1) hjk x)

end Tail

end Ring.DirectLimit
