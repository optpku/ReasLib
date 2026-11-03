/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.FunctorialResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules

/-! # Actual standard derived computation from the specified property-P replacement
For an actual functor H to a cochain homotopy category, replace its DG-module source and
map backwards denominators to the literal reverse underlying cochain edges. No inverse is
selected from a universal-property or invertibility certificate.
-/
@[expose] public section
noncomputable section
universe r v u w
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory
namespace DifferentialGradedModule.PropertyP.StandardDerived
variable {R : Type r} [CommRing R] {A : CochainDGAlgebra.{r, v} R}
variable {C : Type u} [Category.{w} C] [Abelian C]
local instance standardTarget : HasDerivedCategory.{max u w} C := HasDerivedCategory.standard C

end DifferentialGradedModule.PropertyP.StandardDerived
