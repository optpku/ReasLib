/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.CategoryTheory.Sites.EnoughObjects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic cohomology sheaves over objects of a ringed site

This file owns only the reusable objectwise acyclicity predicates.  Their canonical definition
uses ordinary right-derived vanishing for the additive sections functor; a source-facing
cohomology characterization is provided as glue.  The unbounded comparison theorem lives in the
sibling `Acyclic.Comparison` leaf, where its truncation-limit dependencies are explicit.
-/

@[expose] public section

-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory CategoryTheory.Limits Opposite
open scoped RingedSiteCohomology

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom.ModuleDerived.CohomologySheaves

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.CohomologySheaves

end
