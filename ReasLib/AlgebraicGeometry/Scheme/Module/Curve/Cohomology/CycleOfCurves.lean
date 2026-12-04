/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Curve.CycleOfCurves
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cycles of curves and sheaf cohomology

This module re-exports the cyclic incidence condition for integral closed curves
meeting at closed points and the global-section ring action on sheaf cohomology.
It also brings in projective morphisms and the language of schemes over a field
and algebraically closed fields.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
