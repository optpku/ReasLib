/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.MappingCone.Identity
import StacksCheckRecall

@[expose] public section

/-!
# Remark 24.22.5

The reusable identity-cone pair, compatibility, representing-morphism, and bijectivity APIs live
in the neutral `DifferentialGraded.MappingCone.Identity` support leaf.  This file is the
source-facing recall block for the remark.
-/

open SheafOfModules.RingedSite.DifferentialGradedModule.MappingCone

/- Remark 24.22.5: morphisms out of the identity cone are represented by compatible unit-section
   pairs in degrees `0` and `-1`. -/

