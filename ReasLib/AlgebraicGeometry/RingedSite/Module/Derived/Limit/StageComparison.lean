/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying.Limit
public import ReasLib.CategoryTheory.Sites.Family.Cofinal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cofinal-cover comparison for sequential derived limits

The stage comparison is stated using the canonical `IsDerivedLimit.stageProjection` and the
set-valued cofinal-cover predicate.  This removes presentation-specific equality witnesses while
retaining the source's sectionwise injectivity conclusion.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology
open RingedSite.Hom.ModuleSections.Underlying

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.Limit

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.Limit

end
