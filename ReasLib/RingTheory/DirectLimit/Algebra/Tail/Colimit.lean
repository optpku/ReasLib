/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Tail.Core
public import ReasLib.RingTheory.DirectLimit.Tail.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tail direct-limit algebra and equivalences

This leaf owns the algebra structures on a tail direct limit, its canonical
stage maps, and the algebra equivalence with the full direct limit.
-/

@[expose] public section

universe u v

noncomputable section

namespace Ring.DirectLimit.Algebra.Tail

variable {I : Type u} [Preorder I]
variable {A : I → Type v} [∀ i, CommRing (A i)]

/-- The direct limit of the tail is canonically an algebra over the tail base
stage, using the base tail stage `⟨i0, le_rfl⟩`. -/
@[reducible, stacks 00QV "direct-limit algebra tail"]
noncomputable def directLimitAlgebra
    (f : ∀ i j, i ≤ j → A i →+* A j) (i0 : I) :
    Algebra (A i0)
      (Ring.DirectLimit (fun j : Set.Ici i0 ↦ A j.1)
        (fun j k h ↦ f j.1 k.1 h)) :=
  (Ring.DirectLimit.of (fun j : Set.Ici i0 ↦ A j.1)
    (fun j k h ↦ f j.1 k.1 h) ⟨i0, le_rfl⟩).toAlgebra

end Ring.DirectLimit.Algebra.Tail
