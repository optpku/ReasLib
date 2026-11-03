/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenRestriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Lemma 26.3.5: a morphism carrying `U` into `V` has a unique restriction
between the corresponding open subspaces. -/
#check LocallyRingedSpace.Hom.restrictToOpen

#check LocallyRingedSpace.Hom.restrictToOpenImmersion

#check LocallyRingedSpace.Hom.restrictToPreimageOpen

#check LocallyRingedSpace.Hom.preimageOpen.comp

#check LocallyRingedSpace.Hom.IsOpenRestriction

#check LocallyRingedSpace.Hom.IsOpenRestriction.comp

