/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Regular
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Euler
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.K0.CoherentSupport

/-!
# Supported coherent-to-perfect comparison

This module constructs the degree-zero comparison from the Grothendieck group of coherent
sheaves supported on a subset to the triangulated Grothendieck group of perfect complexes
with the same support.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'WithSupport

variable (X : Scheme.{u}) [IsLocallyNoetherian X] (T : Set X)

end AlgebraicGeometry.Scheme.K0'WithSupport

namespace AlgebraicGeometry.Scheme.K0'

variable {X Z : Scheme.{u}} [IsLocallyNoetherian X] [Scheme.Regular X]

section LocallyNoetherian

variable {X Z : Scheme.{u}} [IsLocallyNoetherian X]

end LocallyNoetherian

variable {X Z : Scheme.{u}} [IsNoetherian X] [Scheme.Regular X]

end AlgebraicGeometry.Scheme.K0'
