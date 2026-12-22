/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Indicator vectors of finite sets

A subset-sum inequality and a cover inequality select coordinates in
the same way. Their normal vectors can be indexed by any decidable type.
-/

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- The real coefficient vector selecting the coordinates in `s`. -/
@[expose] public def indicatorVector (s : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ s then 1 else 0

/-- The vector has value one on the selected indices and zero elsewhere. -/
public theorem indicatorVector_apply (s : Finset ι) (i : ι) :
    indicatorVector s i = if i ∈ s then 1 else 0 :=
  rfl

/-- The dot product with the indicator vector sums the selected coordinates. -/
public theorem indicatorVector_dotProduct [Fintype ι] (s : Finset ι) (x : ι → ℝ) :
    dotProduct (indicatorVector s) x = ∑ i ∈ s, x i := by
  simp [indicatorVector, dotProduct]

end Finset
