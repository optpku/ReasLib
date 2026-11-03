/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.Ext

@[expose] public section

/-!
# Relative Ext delta functors

This module packages the relative Ext functor associated to a scheme morphism and two
derived modules, together with the predicate that a derived module on the base represents it.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula

end AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
