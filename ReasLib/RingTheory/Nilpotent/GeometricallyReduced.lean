/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.Localization
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.MinimalPrime
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.Perfect
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.Polynomial
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.PurelyInseparable
public import Mathlib.FieldTheory.Separable
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.TensorProduct

/-!
# Geometrically reduced algebras

Aggregate entry point for reusable closure properties of
`Algebra.IsGeometricallyReduced`.

@stack 030S
@stack 030T
@stack 030U
@stack 030V
-/
