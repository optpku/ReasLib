/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution
import StacksCheckRecall

@[expose] public section

/-!
## Lemma 13.27.2 (Stacks Project, 06XR)

The injective and projective resolution computation maps are owned by
`CochainComplex.InjectiveResolution` and `CochainComplex.ProjectiveResolution`.  This entry
recalls the direct APIs without chapter-local type or theorem aliases.
-/

#check @CochainComplex.InjectiveResolution

#check @CochainComplex.ProjectiveResolution

@[stacks 06XR] #check @CochainComplex.ProjectiveResolution.homotopyAddEquiv

