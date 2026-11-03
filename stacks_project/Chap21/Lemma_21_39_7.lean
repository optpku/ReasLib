/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Evaluation
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/-! Lemma 21.39.7 (08Q9) identifies derived lower shriek with cosimplicial evaluation in both
abelian-group and module-valued forms. The reusable statements are owned by
`CategoryTheory.DerivedColimit`. -/

