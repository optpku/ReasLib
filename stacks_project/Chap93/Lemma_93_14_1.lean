/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.FlatLift.Henselization
import StacksCheckRecall

/-!
# Flat algebra lifts versus pair henselization
-/

@[expose] public section

universe u

/- Lemma 93.14.1: for a surjection `A' → A` of Noetherian rings with nilpotent
kernel, a finite-type flat `A`-algebra `B`, and an ideal `b ⊆ B` such that
`Spec(B) ⟶ Spec(A)` is syntomic on the complement of `V(b)`, `B` has a flat
lift to `A'` if and only if the pair henselization
`henselizationRing (pairOfIdeal b)` has a flat lift to `A'`. -/

end
