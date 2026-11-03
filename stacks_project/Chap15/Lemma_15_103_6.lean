/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Localization.Away

/-!
# Lemma 15.103.6

@stack 0H84
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open DerivedCategory

universe u

/- Lemma 15.103.6 (0H84): for the distinguished triangle given by multiplication by `f`,
localized negative homology of `M` and a lower bound on the cone force `M` to have no negative
homology.  The reusable owner is the arbitrary-cutoff `IsGE` criterion in
`DerivedCategory.LocalizationAway`; the displayed source conclusion is recovered through the
canonical `DerivedCategory.isGE_iff` bridge. -/

#check @DerivedCategory.LocalizationAway.homology

