/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.AdicCompletion.Hausdorff
import StacksCheckRecall

/-!
@stack 091T

Proposition 15.92.5 is recalled from the shared comparison between ordinary adic completeness,
derived completeness, and adic Hausdorffness.  The intersection criterion is owned separately by
the reusable `IsHausdorff` API.
-/

@[expose] public section

/- Proposition 15.92.5 (091T), in the commutative-ring `ModuleCat` formalization: adic completeness
is equivalent to derived completeness together with the vanishing intersection
`⋂ n, I ^ n M = 0`. -/

/- The same equivalence in terms of the canonical `IsHausdorff` predicate. -/

/- Lemma 15.92.3 supplies the derived-completeness half of the comparison. -/

/- The lower-level `031D` owner identifies Hausdorffness with the vanishing intersection. -/
#check @AdicCompletion.of_injective_iff

