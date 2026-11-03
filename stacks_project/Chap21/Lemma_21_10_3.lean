/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

/- Lemma 21.10.3 (Tag 03AX): a covering family determines a coefficient-natural comparison from
its Čech complex to derived sections. Applying homology gives the usual degreewise maps from
Čech cohomology to site cohomology. -/

#check @CategoryTheory.Cech.derivedTarget

#check @CategoryTheory.Cech.DegreeComparison

