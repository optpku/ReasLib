/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Uniqueness
import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Transport
import StacksCheckRecall

@[expose] public section

/-!
# Remark 13.33.2

The reusable owner is `HomotopyColimit.Presentation`, whose cocone and
connecting morphism retain exactly the data of a telescope presentation.
-/

#check @CategoryTheory.HomotopyColimit.IsOf.diagram

#check @CategoryTheory.ObjectProperty.prop_iff_of_iso
#check @CategoryTheory.ObjectProperty.prop_iff_of_isIso
