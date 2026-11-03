/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.SymmetricPower
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

/- Lemma 92.12.1: in the category-over-a-point setting of Example 21.39.1, if `C` has a
pointlike cosimplicial object as in Lemma 21.39.7 and `F` is a flat `B`-module-valued
presheaf with `moduleHomology F 0 = 0`, then the degree-`l` module-valued homology of
the degree-`k` symmetric power of `F` vanishes for all `l < k`. -/

