/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
import StacksCheckRecall

@[expose] public section

/-
Lemma 24.28.1 (tag 0FTF): a denominator-cofinal class of good objects on which a functor
inverts denominators supplies its left-derived functor, and every good object computes its
left-derived value.  The reusable formulation is independent of homotopy categories and
differential graded modules: `LeftDerived.EverywhereDefined.of_subset` retains the stronger
source-definedness assertion, while the pointwise and total-derived consequences follow through
the canonical bridges below.
-/

#check @CategoryTheory.Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
