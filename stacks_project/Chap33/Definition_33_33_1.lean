/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Definition 33.33.1: for a coherent module on a scheme proper over a field, its Euler
characteristic is the signed finite sum of the dimensions of its cohomology groups. -/

