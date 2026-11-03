/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- The named ringed-site models unfold to this standard quotient; infer it
-- directly when the site is hidden behind a localized/source ModuleCat alias.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

/-!
# Local representatives of derived morphisms on ringed sites

This file owns the cover-wise interface for representing a derived morphism by chain maps and
for null-homotopies after localization.  The API is stated for bundled ringed sites, so consumers
do not have to expose the sheafification, exactness, and derived-category implementation of every
slice presentation.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open ComplexShape
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

variable [UnivLE.{max u v, w}]

namespace IsStrictlyPerfect





end IsStrictlyPerfect

end RingedSite.CochainComplex
