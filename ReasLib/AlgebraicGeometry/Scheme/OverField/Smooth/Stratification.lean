/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.SmoothLocus
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement

/-!
# Smooth stratifications after purely inseparable extension

This file records a finite smooth stratification of a finite-type scheme after
reduction and a suitable finite purely inseparable extension of the base field.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField
