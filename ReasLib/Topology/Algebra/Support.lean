/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Scalar multiplication on topological support

Pointwise multiplication by a real scalar function that is one on the topological
support of a function into a real normed space leaves that function unchanged.
Outside its topological support, the function already vanishes.
-/

public section

namespace Function

/-- Pointwise multiplication by a real scalar function equal to `1` on the topological
support of `u` fixes `u`. -/
theorem eq_smul_of_eqOn_one_tsupport
    {α : Type*} [TopologicalSpace α]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : α → F} {η : α → ℝ}
    (hη : Set.EqOn η 1 (tsupport u)) :
    u = fun x ↦ η x • u x := by
  funext x
  by_cases hx : x ∈ tsupport u
  · -- On the support, the cutoff is exactly `1`.
    have hηx : η x = 1 := hη hx
    simp [hηx]
  · -- Off the support, the function already vanishes.
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hu0]

end Function
