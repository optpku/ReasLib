/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Perfect

@[expose] public section

universe u

/- Lemma 47.24.10: for a perfect homomorphism `f : R →+* A` of Noetherian rings,
the presentation-defined value `f⁗(K)` is isomorphic to the derived tensor product of `K`
over `R` with `f⁗(R)`. -/

