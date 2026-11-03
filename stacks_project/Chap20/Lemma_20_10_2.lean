/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.DeltaFunctor
import StacksCheckRecall

@[expose] public section

/- Lemma 20.10.2 (Tag 01EK): the cohomological Cech delta-functor owner is the generic exact
cochain-complex construction specialized to ringed-site presheaf modules. -/

open CategoryTheory
open SheafOfModules.RingedSite.Cech

