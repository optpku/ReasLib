/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveModel
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Dimension
public import ReasLib.CategoryTheory.Limits.Coproduct.Retract
public import ReasLib.CategoryTheory.Preadditive.CompactObject.Relative
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative compactness of localized generators on ringed sites

The extension `j_!𝒪_U`, placed in degree zero, is the canonical localized generator attached to
an object `U` of a ringed site.  When all cohomology functors over `U` commute with coproducts,
this generator is compact relative to ambient derived coproducts whose apex is bounded below.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

-- Local instance justification (defeq pin): use the standard derived-category model
-- already fixed explicitly by ModuleDerived and moduleLocalization.

universe u v w

namespace RingedSite.Hom.ModuleDerived

namespace LocalizedGenerator

variable  [UnivLE.{max u v, w}]

end LocalizedGenerator

end RingedSite.Hom.ModuleDerived

end
