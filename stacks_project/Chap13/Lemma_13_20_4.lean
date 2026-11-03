/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived
import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Functoriality
import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented.Functoriality
import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence.Augmented.Model
import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Universal
import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksCheckRecall

@[expose] public section

/- Lemma 13.20.4 is a recall block for the standard five-term homology
sequence, the degree-zero and injective-acyclicity facts for ordinary right
derived functors, and the acyclicity-based universality criterion for the
bounded-below derived delta functor.  In particular, the source item does not
introduce a second, placeholder-valued cohomological delta functor. -/

@[stacks 015B] #check @CategoryTheory.Functor.rightDerivedZeroIsoSelf
@[stacks 015B] #check @CategoryTheory.Functor.isZero_rightDerived_obj_injective_succ

#check @CategoryTheory.CohomologicalDeltaFunctor.IsUniversal.desc

#check @CategoryTheory.CohomologicalDeltaFunctor.exactWindow

#check @CategoryTheory.CohomologicalDeltaFunctor.augmentedWindow

end
