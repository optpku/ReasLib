/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Finite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.FieldTheory.PurelyInseparable.HigherTrace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RingHom.PurelyInseparable

/-!
# Higher traces and differentials in positive characteristic

This module re-exports higher trace constructions for purely inseparable extensions,
relative differentials, and exterior powers of module sheaves. It also brings together
function-field degrees of morphisms of integral schemes, coherent modules under finite
morphisms, and the height-one criterion for extending generic-fiber maps to reflexive hulls.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PurelyInseparableTrace

end AlgebraicGeometry.Scheme.PurelyInseparableTrace
