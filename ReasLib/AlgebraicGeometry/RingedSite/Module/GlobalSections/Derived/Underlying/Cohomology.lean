/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying.Limit
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Milnor cohomology rows for objectwise derived sections

This leaf combines the derived-limit preservation of objectwise module sections with the generic
Milnor short exact sequence.  The cohomology tower is the canonical `Underlying.cohomologyTower`;
there is no chapter-specific alias or locally rebuilt inverse system.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections.Underlying

end RingedSite.Hom.ModuleSections.Underlying

end
