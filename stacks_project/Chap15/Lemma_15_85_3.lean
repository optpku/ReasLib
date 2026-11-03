/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.Representative
import StacksCheckRecall

/-!
# Two-term representatives

This file is the source-facing recall for Lemma 15.85.3.

@stack 0G9E
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.85.3 (1): a derived module concentrated in degrees `-1` and `0` has a two-term
representative with free degree-zero term. -/

/- Lemma 15.85.3 (2): under the Noetherian and finite-cohomology hypotheses, the representative
can be chosen finite in both terms and finite free in degree zero. -/

@[stacks 0G9E "two-term representative predicate"]
#check fun {R : Type u} [Ring R] (K : DerivedCategory (ModuleCat R))
    (P : CochainComplex (ModuleCat R) ℤ) =>
  (IsTwoTermRepresentative K P : Prop)
