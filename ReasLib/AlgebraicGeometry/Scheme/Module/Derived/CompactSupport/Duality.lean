/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteDual
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

open Scheme.FiniteTypeSeparatedOver

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
