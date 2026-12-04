/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.VectorFields

/-!
# Imports for vector fields on stable curves

This module reexports the relative structure-sheaf derivation setup for
curves, including the condition that a derivation vanishes on sections
of every open. It also brings in the rational tail and bridge
constructions, which describe how a component meets the closure of
its complement as a subscheme.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.SchemeOverField
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
