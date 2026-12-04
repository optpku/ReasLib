/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Separable
public import ReasLib.AlgebraicGeometry.Curve.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Frobenius and purely inseparable maps of curves

This module reexports relative Frobenius for schemes and varieties,
including iteration, composition and naturality. It brings these
constructions together with the purely inseparable and nonconstant
morphism interfaces used to study curves over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
