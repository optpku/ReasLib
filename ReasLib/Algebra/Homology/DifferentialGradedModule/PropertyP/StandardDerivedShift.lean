/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.StandardDerived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import Mathlib.CategoryTheory.Shift.Localization

/-! # Explicit shift comparisons for the actual property-P derived model
The shift payload comes from the actual shifted augmentation and its formal denominator edge,
then the actual property-P augmentation and the supplied strict homotopy shift maps of H.
-/
@[expose] public section
noncomputable section
universe r v u w
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory
namespace DifferentialGradedModule.PropertyP.StandardDerivedShift
variable {R : Type r} [CommRing R] {A : CochainDGAlgebra.{r, v} R}
variable {C : Type u} [Category.{w} C] [Abelian C]
local instance standardTarget : HasDerivedCategory.{max u w} C := HasDerivedCategory.standard C

end DifferentialGradedModule.PropertyP.StandardDerivedShift
