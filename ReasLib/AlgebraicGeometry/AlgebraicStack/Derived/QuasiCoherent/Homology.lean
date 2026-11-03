/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Homology
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Homological
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.FppfSerreQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent

/-!
# Cohomology of D_QCoh on an algebraic stack

Degree-`i` cohomology on `DerivedLQCohFbc` composed with the Serre quotient
`Q` inverts the Verdier system of parasitic cohomology, and therefore factors
uniquely through `DerivedQCoh` as a cohomological functor
`H^i : DerivedQCoh X ⥤ FppfModules.LQCohFbc.Quotient X`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty CategoryTheory.ObjectProperty.VerdierQuotient
open AlgebraicGeometry.GroupoidsOver
open DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.DerivedQCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack.DerivedQCoh
