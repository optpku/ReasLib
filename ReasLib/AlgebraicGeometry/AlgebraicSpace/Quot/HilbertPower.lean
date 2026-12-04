/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Hilbert
public import ReasLib.CategoryTheory.Monoidal.InvertibleTensorPower
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Tensor power and polynomial imports for Quot

This module extends the imports for Hilbert polynomials of Quot families with
invertible objects in monoidal categories, tensor powers, and the definitions
for evaluating polynomials.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Quot
