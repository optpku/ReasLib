/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor.Instances
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import ReasLib.CategoryTheory.Pro.Presentation
public import ReasLib.CategoryTheory.Pro.ModuleLimit

/-!
# The actual tensor-to-ideal-product comparison

The source comparison of duality.tex is the derived tensor counit followed
by multiplication into I^nF. Multiplication is constructed by factoring the
unit action through the image defining the ideal-power product subobject.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory ComplexShape
open Scheme.Modules Scheme.Modules.IdealPowerComplex
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem.TensorComparison

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem.TensorComparison
