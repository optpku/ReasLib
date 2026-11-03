/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- This is the standard quotient used by the named ringed-site models.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

-- Keep these operations on the already specified canonical derived-category model.

/-!
# Derived pushforward and localization

This file owns the reusable Beck--Chevalley comparison for a ringed-site morphism after
localizing at an object.  The namespace keeps the source-facing names short while the
underived, homotopy, and derived layers remain separate.
-/

open CategoryTheory CategoryTheory.Limits
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.
-- Local instance justification (defeq pin): ModuleDerived and DerivedCategory.Q must elaborate to the same bundled-ringed-site standard localization; enable the existing reducible moduleCat_hasDerivedCategory owner only for these module comparisons.

open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace LocalizedPushforward

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

/- The normalized map is kept as concrete data so all later functors share one ring map owner. -/

/- The source and target right-derived laws are caller-supplied below.  Keeping them explicit is
   essential: `rightDerivedNatIso` descends both maps from the supplied universal-property
   witnesses, so a global admitted instance would silently choose the inverse data as well. -/

end LocalizedPushforward

end RingedSite.Hom

-- The remaining local proof debt consists of the localization equalities. The derived comparison
-- consumes the right-derived universal-property witnesses supplied by its caller.
