/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.FieldTheory.PurelyInseparable.FiniteTower

/-!
# Imports for purely inseparable maps of curves

This module collects nonconstant curve morphisms, function-field degrees,
and regularity of schemes. It also exports purely inseparable ring maps
and finite purely inseparable field-extension towers whose successive
steps adjoin a `p`th root and have degree `p`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
