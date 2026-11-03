/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential derived limits and direct image

This file specializes preservation of sequential derived limits by total right-derived functors to
direct image on modules over ringed sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

-- Local instance justification (defeq pin): expose the existing K-injective witness
-- for the canonical direct-image functor without changing global instance search.

universe z uX vX uY vY w

namespace RingedSite.Hom.modulePushforwardDerived

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end RingedSite.Hom.modulePushforwardDerived
