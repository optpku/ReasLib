/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Cohomology.Images
import StacksCheckRecall

@[expose] public section

/- Lemma 20.36.5 (0DXG) uses the canonical stage-one images of the module-valued site-cohomology
tower.  Their intersection and the Mittag–Leffler consequence are owned by ReasLib, so this
chapter file remains a direct source-label recall. -/

#check @CategoryTheory.siteModuleCohomologyFunctor

#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.IsPresented

