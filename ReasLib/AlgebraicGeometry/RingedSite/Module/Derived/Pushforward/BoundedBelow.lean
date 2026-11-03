/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteLimits
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-below derived pushforward on ringed-site modules

The bounded-below direct image is the canonical right-derived functor of the
additive module pushforward.  Its acyclicity witness remains an explicit
typeclass input, shared by all downstream restrictions.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace modulePushforwardDerivedPlus

end modulePushforwardDerivedPlus

end RingedSite.Hom

end
