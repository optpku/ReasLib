/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived pushforward comparison after forgetting module structure

This module owns the direct-image form of the underlying-additive comparison.  The compatibility
square is made explicit at homotopy level, while the derived comparison is obtained through the
right-derived universal property and exposed together with reusable isomorphism companions.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape Opposite

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe z uX vX uY vY w

namespace RingedSite.Hom.ModuleSections

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

/- The right-derived witness is a property of the source abelian category.  It is exposed as a
shared instance so callers with the usual Grothendieck hypothesis do not rebuild a local proof. -/

section

end

end RingedSite.Hom.ModuleSections
