/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution.Injective.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Comparison
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.Family.Cofinal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Basiswise truncation-limit hypotheses

This leaf owns the local vanishing predicates used in truncation-limit arguments.  The predicates
are separated from the comparison theorem so that a later argument can reuse the same basiswise
conditions with a different derived-limit construction.
-/

open CategoryTheory CategoryTheory.Limits Opposite
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open scoped RingedSiteCohomology

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.Limit

variable [UnivLE.{max u v, z}]

namespace Basis

end Basis

namespace Comparison

end Comparison

namespace Resolution

end Resolution

end RingedSite.Hom.ModuleDerived.Limit

end
