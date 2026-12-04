/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.FractionClass
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Principal-open Čech imports for local cohomology

This module collects the principal-open Čech interfaces associated with a
finite family of global sections, including restriction to their common zero
locus. It also re-exports the natural isomorphism expressing that an exact
additive functor commutes with homology in each degree on derived categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace ModuleCech.LocalCohomology

variable {X : Scheme.{u}}

end ModuleCech.LocalCohomology

end
