/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential derived limits of objectwise sections

This leaf owns the sequential-limit API for module-valued sections and their underlying additive
model without adding derived-limit dependencies to the basic comparison file.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections

namespace Underlying

end Underlying

end RingedSite.Hom.ModuleSections
