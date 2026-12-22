/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Coordinate sums of finite real vectors -/

namespace MeasureTheory

/-- Summing the coordinates of a real vector is measurable for the product sigma algebra. -/
public theorem measurable_fin_sum_apply (n : ℕ) :
    Measurable (fun z : Fin n → ℝ ↦ ∑ i, z i) := by
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i

end MeasureTheory
