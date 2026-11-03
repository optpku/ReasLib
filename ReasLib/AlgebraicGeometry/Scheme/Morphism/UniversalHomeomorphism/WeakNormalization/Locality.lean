/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Open
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.WeakNormalization.Affine
public import Mathlib.Data.List.TFAE

/-!
# Locality of weak normality

This module gives affine and open-cover criteria for weak normality and records preservation under
restriction to open subschemes.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X]

end AlgebraicGeometry.Scheme
