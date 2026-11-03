/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

/- Lemma 21.10.2 (Tag 03AW): degree-zero Čech cohomology of an abelian sheaf is its sections,
and positive-degree Čech cohomology vanishes on injective coefficients.  The reusable owners are
the sheaf-level Čech functor and its degree-zero and acyclicity comparison statements. -/

@[stacks 03AW "Čech cohomology functor on abelian sheaves"]
#check @CategoryTheory.cechCohomologyOnSheaves

