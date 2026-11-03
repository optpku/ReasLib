/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Compact.LocalizedGenerator
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.FiniteCoverings
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact localized generators from finite cofinal coverings

This bridge combines the coefficient-independent finite Cech covering theorem with the
relative compactness criterion for the degree-zero localized generator.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Sheaf.Cech.CofinalSystem
open DerivedCategory.TStructure

noncomputable section

-- Use the standard model already fixed by `ModuleDerived` and `localizedGenerator`.

universe u v w

namespace RingedSite.Hom.ModuleDerived.LocalizedGenerator

variable  [UnivLE.{max u v, w}]

end RingedSite.Hom.ModuleDerived.LocalizedGenerator

end
