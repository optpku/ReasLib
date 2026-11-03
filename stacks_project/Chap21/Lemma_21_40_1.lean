/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Computation
import StacksCheckRecall

@[expose] public section

/- Lemma 21.40.1 (08PI): for a presheaf on the total category of a fibred category, the
fiberwise bar-complex homology objects, their cartesian restriction maps, the resulting presheaf
and sheafification, and the associated-sheaf comparison are reusable owners in
`ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar`.  The projective-resolution presentation
is a separately tagged comparison view. This chapter entry is recall-only and introduces no
second API. -/

@[stacks 08PG "projective model of fiber category homology"]
#check @CategoryTheory.FiberedCategoryOver.FiberHomology.Derived.homology

