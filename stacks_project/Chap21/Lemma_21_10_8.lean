/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Surjectivity
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

/- Lemma 21.10.8 (03F8): cofinal vanishing of first Cech cohomology makes the right map of a
short exact sequence of abelian sheaves surjective on sections.  The reusable owner is the
degree-parametric cofinal-vanishing predicate specialized to degree one. -/

#check @CategoryTheory.Cech.VanishesCofinally

#check @CategoryTheory.Sheaf.Cech.VanishesCofinally

