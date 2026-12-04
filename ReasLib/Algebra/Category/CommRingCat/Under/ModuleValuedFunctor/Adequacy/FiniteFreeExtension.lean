/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.FlatBaseChange
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.WeightGrading

/-!
# Flat base change and grading for finite free presentations

This module re-exports adequacy via kernel presentations, including the
finite free case, and the condition that extending scalars along a flat
algebra map recovers the functor value on the target. It also exposes the
Laurent polynomial and degree-zero tools used to study weights on graded
algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor

end ModuleValuedFunctor
