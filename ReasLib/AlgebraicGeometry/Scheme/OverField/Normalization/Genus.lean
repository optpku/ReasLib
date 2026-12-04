/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.ProperBirational
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus

/-!
# Normalization and cohomology of curves

This module re-exports normalization over the base field for schemes locally of
finite type, including finiteness and the decomposition by irreducible
components. It brings these tools together with curves, the regular locus,
and cohomological descent for the study of proper birational morphisms.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField.Normalization

end AlgebraicGeometry.SchemeOverField.Normalization
