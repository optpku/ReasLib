/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Exact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization.KInjective
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Hom-complex cohomology after localized restriction

This leaf is the ringed-site specialization of the generic exact-functor comparison in
`CochainComplex.Resolution`.  Extension by zero supplies the exact left adjoint to restriction,
so an ambient K-injective target remains K-injective after localization automatically.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape DerivedCategory
open RingedSite.Hom

-- Local instance justification (defeq pin): DerivedCategory.Q, ModuleDerived, localizedRestrictionDerived, and shifted Hom comparisons must share the explicit standard module-sheaf derived-category owner.

noncomputable section

universe u v w z

namespace RingedSite.Hom.LocalizedRestriction.Homology

variable   [UnivLE.{max u v, z}]

end RingedSite.Hom.LocalizedRestriction.Homology
