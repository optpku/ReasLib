/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.FiberDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open ModuleCat.UpperShriek

noncomputable section

universe u

/- Lemma 47.25.7: for a finite-type map of Noetherian rings, nonvanishing at `q` of
degree-`i` cohomology of the relative dualizing complex associated to a polynomial
presentation forces `-(d : ℤ) ≤ i`, where `d` is the dimension of the fibre over `p` at
`q`. -/

