/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.RationalSingularity.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Subobject
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec

/-!
# Ideal sheaves for special fibers

This module brings together affine ideal-sheaf data and its pullback along
scheme morphisms, as used to describe the special fiber over a closed point.
It re-exports ideal sheaves of effective Cartier divisors, sections of
subobjects of module sheaves, scheme global sections, and cohomological tools
for rational singularities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace IsRationalSingularity

end IsRationalSingularity
