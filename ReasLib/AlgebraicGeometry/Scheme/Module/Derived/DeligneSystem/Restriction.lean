/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition

/-!
# Restriction maps between Deligne extensions

This module constructs and characterizes the canonical morphisms between compactly supported
Deligne extensions associated to nested open immersions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open DerivedCategory.Bounded.CohomologyIn
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.Modules.IdealPowerComplex

variable {X : Scheme.{v}}

end AlgebraicGeometry.Scheme.Modules.IdealPowerComplex

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

open Scheme.Modules.IdealPowerComplex

variable {X U U' : Scheme.{v}}

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
