/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CohomologyIn
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre.Adjunction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology-in equivalences from exact pushforward

This leaf specializes weak-Serre transfer across an adjunction to modules on ringed sites.  It
then combines that target-side transfer with the bounded-basis criterion for the total derived
pullback.  The target weak-Serre certificate stays an ordinary theorem result: it is not installed
as a parameterized global instance.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe wι w z uX vX uY vY

namespace RingedSite.Hom.moduleDerivedCohomologyIn

variable [UnivLE.{max uX vX, max z vX vY}]
variable [UnivLE.{max uY vY, max z vX vY}]

end RingedSite.Hom.moduleDerivedCohomologyIn

end
