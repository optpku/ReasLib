/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable.Criterion
import StacksCheckRecall

open CategoryTheory

universe u

/- Theorem 90.18.2: a functor is prorepresentable if and only if it is a
 deformation functor, its tangent space is finite-dimensional, and its canonical
 derivation-to-tangent map is injective. -/

