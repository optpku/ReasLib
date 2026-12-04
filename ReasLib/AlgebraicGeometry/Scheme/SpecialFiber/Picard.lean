/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.PrimitiveDivisor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard

/-!
# Picard groups and conormal sheaves for special fibres

This module brings together the special-fibre divisor imports, conormal
sheaves and their comparison maps, and the Picard group of a scheme, which
records tensor classes of invertible modules. It also re-exports results on
orders of group elements.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
