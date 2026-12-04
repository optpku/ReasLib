/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus

/-!
# Arithmetic genus and purely inseparable maps

This module brings together the arithmetic-genus setup for curves and the
maps on function fields induced by morphisms of integral schemes. It also
reexports the interfaces for purely inseparable ring maps, nonconstant curve
morphisms, and smooth and regular schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
