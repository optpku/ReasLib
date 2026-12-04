/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableDegree
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Field
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus

/-!
# Imports for geometric genus bounds

This module reexports the geometric genus of curves and the construction of
reduced one-dimensional irreducible components. It also brings together
separable degrees of field extensions, global-sections algebras of proper
schemes, and the action of the global-sections ring on sheaf cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GeometricGenus

end AlgebraicGeometry.GeometricGenus
