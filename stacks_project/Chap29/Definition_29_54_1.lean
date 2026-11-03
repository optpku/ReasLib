/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

variable (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]

/- Definition 29.54.1: the normalization morphism from the normalization of `X` in the
generic-point residue-field coproduct map to `X`. -/

