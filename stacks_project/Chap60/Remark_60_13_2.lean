/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.SecondOrder
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineObject
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

noncomputable section

universe u

open CrystallineObject.DividedPowerSecondOrderThickening

/- Remark 60.13.2: The second-order crystalline thickening by divided-power relative
one-forms in two directions and their exterior two-forms. -/

