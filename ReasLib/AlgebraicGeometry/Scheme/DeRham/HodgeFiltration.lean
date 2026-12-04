/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.CategoryTheory.Filtration.Indexed
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Imports for the de Rham Hodge filtration

The decreasing Hodge filtration on the de Rham complex keeps forms of degree
at least `p` in its `p`th stage. This module brings together the brutal lower
truncations that model those stages, derived global sections, and indexed
decreasing filtrations by subobjects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham
