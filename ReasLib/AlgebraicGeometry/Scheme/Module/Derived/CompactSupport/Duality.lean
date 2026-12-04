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

/-!
# Ingredients for compact-support duality

This module gathers the cohomology and pro-object presentation interfaces for
compact-support pushforward with the duality imports for proper morphisms.
It also exports the finite topology on the algebraic dual of a vector space,
induced by restriction to the duals of its finite-dimensional subspaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

open Scheme.FiniteTypeSeparatedOver

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
