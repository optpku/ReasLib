/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stage algebras on cofinal tails

This leaf owns the base-stage algebra structures and algebra-valued transition
maps for a cofinal tail.  The companion Colimit leaf owns the tail
direct-limit maps and equivalences.
-/

@[expose] public section

universe u v

noncomputable section

namespace Ring.DirectLimit.Algebra.Tail

variable {I : Type u} [Preorder I]
variable {A : I → Type v} [∀ i, CommRing (A i)]

/-- A stage of the tail above `i0` is canonically an algebra over the base
stage through the transition map out of `i0`. -/
@[reducible, stacks 00QV "direct-limit algebra tail"]
noncomputable def stageAlgebra
    (f : ∀ i j, i ≤ j → A i →+* A j) (i0 : I) (j : Set.Ici i0) :
    Algebra (A i0) (A j.1) :=
  (f i0 j.1 j.2).toAlgebra

end Ring.DirectLimit.Algebra.Tail
