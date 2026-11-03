/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.WeakIdealCompletion
import StacksCheckRecall

public import Mathlib.Tactic.CrossRefAttribute
public import stacks_project.Chap87.Lemma_87_19_8
public import stacks_project.Chap87.Lemma_87_19_13_Functor

/-!
# Example 87.19.11

If `B` is weakly admissible and `A` is a `B`-algebra with no topology, the
weak-ideal completion `weakIdealCompletion B A` is weakly admissible, the
algebra map `B → (A)^∧` is taut, and `Spf((A)^∧) ⟶ Spf(B)` is representable
by algebraic spaces as in Lemma 87.19.8.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalRing
open AlgebraicGeometry.AffineFormalAlgebraicSpace AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Example 87.19.11: The weak-ideal completion of an arbitrary algebra over a
weakly admissible ring induces a formal-spectrum morphism representable by
algebraic spaces, as a taut special case of Lemma 87.19.8. -/

#check (TopologicalRing.instIsWeaklyAdmissibleRing_weakIdealCompletion :
  ∀ (B A : Type u) [CommRing B] [TopologicalSpace B] [CommRing A] [Algebra B A]
    [IsWeaklyAdmissibleRing B], IsWeaklyAdmissibleRing (weakIdealCompletion B A))

