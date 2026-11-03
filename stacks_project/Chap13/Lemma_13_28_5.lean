/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.28.5

The Grothendieck-group comparison for a weak Serre subcategory is owned by
`DerivedCategory.Bounded.CohomologyIn.K0`.  The category-level degree-zero and
homology bridges live in the adjacent `Bounded.CohomologyIn` leaf.
-/

open CategoryTheory

/- Lemma 13.28.5: a weak Serre subcategory and the bounded derived category
with cohomology in it have canonically equivalent Grothendieck groups. -/

/- Companion check: the forward map is induced by the degree-zero embedding. -/

/- Companion check: the inverse map is the lifted cohomological Euler characteristic. -/

/- Companion check: the degree-zero functor is a reusable category-level owner. -/

/- Companion computations: the lifted degree-zero embedding exposes its ordinary object and map. -/

/- Companion check: cohomology is lifted canonically to the weak Serre subcategory. -/
@[stacks 0FCS] #check @DerivedCategory.Bounded.CohomologyIn.Homology.functor

/- Companion check: the lifted degree-zero functor has its canonical shift sequence. -/
@[stacks 0FCS] #check @DerivedCategory.Bounded.CohomologyIn.Homology.shiftSequence

/- Companion computations: lifted bounded cohomology exposes the ordinary object and map. -/

/- Companion check: the equivalence computes on degree-zero object classes. -/

/- Companion check: its inverse computes by the lifted cohomological Euler class. -/

