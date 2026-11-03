/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.HomCohomology
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.71.5

@stack 00LT
-/

/- Reusable lift and induced-map objects behind the three source clauses. -/

#check @CategoryTheory.ProjectiveResolution.Hom.comp

