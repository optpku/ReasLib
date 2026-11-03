/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Numerical.TensorPower
import StacksCheckRecall

/-! # Tensor-power numerical substacks of coherent sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open scoped Bicategory

universe u

/- Lemma 108.4.9 (1): the numerical substack for a finite list of perfect derived
modules is open for every prescribed function on its integral tensor-power indices. -/

/- Lemma 108.4.9 (2): the numerical substack for a finite list of perfect derived
modules is closed for every prescribed function on its integral tensor-power indices. -/

