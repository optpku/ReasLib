/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect.Duality
import StacksCheckRecall

@[expose] public section

/- Lemma 21.48.4 (1) (08JJ): the closed-monoidal dual of a perfect derived module sheaf is
perfect. -/

/- Lemma 21.48.4 (2) (08JJ): the canonical bidual comparison of a perfect derived module sheaf
is invertible. -/

/- Lemma 21.48.4 (3) (08JJ): tensoring with the dual of a perfect object computes its internal
Hom functor. -/

#check @CategoryTheory.MonoidalClosed.Dual.tensorComparison
#check @CategoryTheory.MonoidalClosed.Dual.tensorComparisonNatTrans

/- Lemma 21.48.4 (4) (08JJ): the degree-zero tensor-dual comparison is bijective. -/

#check @CategoryTheory.MonoidalClosed.Dual.homComparison
