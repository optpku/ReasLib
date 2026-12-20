/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.PolarCone

/-!
# Evaluating polar cone membership by inner products

In a real Hilbert space, the linear functional associated to a vector `y`
by `InnerProductSpace.toDual` belongs to the polar cone of a set exactly
when the inner product of `y` with every point of the set is nonpositive.
Equivalently, `-y` belongs to the inner dual cone, which uses nonnegative
inner products.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real inner product space, the polar cone condition for `toDual y` is the inequality
`⟪y, x⟫ ≤ 0` on the set. -/
lemma toDual_mem_polar_cone_iff (s : Set H) (y : H) :
    ((InnerProductSpace.toDual ℝ H y : StrongDual ℝ H) : Module.Dual ℝ H) ∈
        (polar_cone s : Set (Module.Dual ℝ H)) ↔
      ∀ x, x ∈ s → ⟪y, x⟫_ℝ ≤ 0 := by
  simpa [InnerProductSpace.toDual_apply_apply] using
    (mem_polarCone_iff (E := H) (K := s)
      (φ := ((InnerProductSpace.toDual ℝ H y : StrongDual ℝ H) : Module.Dual ℝ H)))

/-- In a real inner product space, the polar cone condition for `toDual y` is equivalent to
membership of `-y` in the inner dual cone of the set. -/
lemma toDual_mem_polar_cone_iff_neg_mem_innerDual (s : Set H) (y : H) :
    ((InnerProductSpace.toDual ℝ H y : StrongDual ℝ H) : Module.Dual ℝ H) ∈
        (polar_cone s : Set (Module.Dual ℝ H)) ↔ (-y) ∈ (ProperCone.innerDual (E := H) s : Set H) := by
  constructor
  · intro hy
    -- `0 ≤ ⟪x, -y⟫` is the same as `⟪x, y⟫ ≤ 0`.
    refine (ProperCone.mem_innerDual (E := H) (s := s) (y := -y)).2 ?_
    intro x hx
    have hx' : ⟪y, x⟫_ℝ ≤ 0 :=
      (toDual_mem_polar_cone_iff (H := H) (s := s) (y := y)).1 hy x hx
    simpa [inner_neg_right, real_inner_comm] using (neg_nonneg.2 hx')
  · intro hy
    refine (toDual_mem_polar_cone_iff (H := H) (s := s) (y := y)).2 ?_
    intro x hx
    have hx' : 0 ≤ ⟪x, -y⟫_ℝ :=
      (ProperCone.mem_innerDual (E := H) (s := s) (y := -y)).1 hy hx
    -- Convert back to `⟪x, y⟫ ≤ 0`.
    have hx'' : 0 ≤ -⟪x, y⟫_ℝ := by
      simpa [inner_neg_right] using hx'
    simpa [real_inner_comm] using (neg_nonneg).1 hx''


end InnerProductSpace
