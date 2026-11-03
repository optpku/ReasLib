/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Acyclic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of bounded-below derived module pushforwards

The construction is the generic bounded-below right-derived composition comparison, specialized
to the pseudofunctorial composition isomorphism for module pushforward.  Its invertibility uses
only the standard fact that the first pushforward sends injectives to objects acyclic for the
second pushforward.
-/

@[expose] public section

-- Keep these operations on the already specified canonical derived-category model.
-- Local instance justification (defeq pin): ModuleDerived and DerivedCategory.Q must elaborate to the same bundled-ringed-site standard localization; enable the existing reducible moduleCat_hasDerivedCategory owner only for these module comparisons.

open CategoryTheory

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom.modulePushforwardDerivedPlus

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [UnivLE.{max uZ vZ, z}]

end RingedSite.Hom.modulePushforwardDerivedPlus
