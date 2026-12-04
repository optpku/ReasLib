/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSystem
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.GenusZero
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Very ampleness and linear systems on genus-zero curves

This module re-exports maps to projective space defined by generating linear
systems, relative very ampleness, and closed immersions. It also brings in
the genus-zero cohomology module and the vector spaces of global sections
of sheaves on schemes over a field.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open ProjectiveSpace.VectorSpace.LinearSystem
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
