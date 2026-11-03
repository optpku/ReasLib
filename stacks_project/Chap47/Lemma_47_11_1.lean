/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.IdealExt
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 47.11.1 (1): the `I`-depth of `M` is the least degree in which
`CategoryTheory.Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A M) i`
is nontrivial. -/

/- Lemma 47.11.1 (2): the `I`-depth of `M` is the least degree in which
`(localCohomology I i).obj (ModuleCat.of A M)` is not a zero object. -/

/- Lemma 47.11.1 (3): below the `I`-depth of `M`,
`CategoryTheory.Abelian.Ext (ModuleCat.of A N) (ModuleCat.of A M) i` is
subsingleton for every finite `N` annihilated by a power of `I`. -/

