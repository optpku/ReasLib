/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.TangentCone.UnitBall

/-!
# Normal cone of the closed unit ball

At a boundary point of the closed unit ball in a real inner product space,
the normal cone is the ray of nonnegative multiples of that point. At an
interior point, the normal cone consists only of zero. The proof uses the
nonpositive polar of the tangent cone.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 6.
-/

open scoped InnerProductSpace Pointwise

universe u

namespace Set

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At a point of a convex set, normal vectors have nonpositive inner product with every
tangent direction, and every vector with this property is normal. -/
private theorem mem_normalCone_iff_inner_nonpos_on_tangentCone
    {C : Set H} {x u : H} (hC : Convex ℝ C) (hx : x ∈ C) :
    u ∈ Set.normalCone C x ↔ ∀ y ∈ Set.tangentCone C x, ⟪y, u⟫_ℝ ≤ 0 := by
  rw [Set.mem_normalCone_iff, Set.tangentCone_of_mem hx]
  have hconvex : Convex ℝ (C - ({x} : Set H)) := hC.sub (convex_singleton x)
  constructor
  · rintro ⟨_, h⟩
    have hclosed : IsClosed {y : H | ⟪y, u⟫_ℝ ≤ 0} :=
      isClosed_le (continuous_id'.inner continuous_const) continuous_const
    have hsubset : Set.cone (C - ({x} : Set H)) ⊆ {y : H | ⟪y, u⟫_ℝ ≤ 0} := by
      intro y hy
      obtain ⟨r, hr, hy⟩ := (mem_cone_iff_exists_pos_smul_mem hconvex).mp hy
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hy
      obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_sub.mp hv
      have hwx := Set.mem_singleton_iff.mp hw
      subst w
      change ⟪r • (z - x), u⟫_ℝ ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (h z hz)
    exact fun y hy ↦ closure_minimal hsubset hclosed hy
  · intro h
    refine ⟨hx, fun z hz ↦ h (z - x) (subset_closure ?_)⟩
    exact (mem_cone_iff_exists_pos_smul_mem hconvex).mpr
      ⟨1, zero_lt_one, Set.mem_smul_set.mpr
        ⟨z - x, Set.sub_mem_sub hz (Set.mem_singleton x), one_smul ℝ _⟩⟩

/-- At a point `x` of norm one, a vector is normal to the closed unit ball exactly when
it is a nonnegative scalar multiple of `x`. -/
public theorem mem_normalCone_closedUnitBall_iff {x u : H} (hx : ‖x‖ = 1) :
    u ∈ Set.normalCone (Metric.closedBall (0 : H) 1) x ↔ ∃ a : ℝ, 0 ≤ a ∧ u = a • x := by
  have hx_ball : x ∈ Metric.closedBall (0 : H) 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.le
  rw [mem_normalCone_iff_inner_nonpos_on_tangentCone (convex_closedBall (0 : H) 1) hx_ball,
    tangentCone_closedUnitBall_eq_halfspace hx]
  change (∀ y : H, ⟪y, x⟫_ℝ ≤ 0 → ⟪y, u⟫_ℝ ≤ 0) ↔ _
  constructor
  · intro h
    let a : ℝ := ⟪u, x⟫_ℝ
    let v : H := u - a • x
    have hvx : ⟪v, x⟫_ℝ = 0 := by
      dsimp [v, a]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
        one_pow, mul_one, sub_self]
    have hvu_nonpos : ⟪v, u⟫_ℝ ≤ 0 := h v hvx.le
    have hu_decomp : u = v + a • x := by
      dsimp [v]
      abel
    have hvu : ⟪v, u⟫_ℝ = ‖v‖ ^ 2 := by
      rw [hu_decomp, inner_add_right, real_inner_smul_right, hvx, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have hv_zero : v = 0 := norm_eq_zero.mp (by nlinarith [hvu, hvu_nonpos])
    have hx_neg : ⟪-x, x⟫_ℝ ≤ 0 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq]
      exact neg_nonpos.mpr (sq_nonneg ‖x‖)
    have hnega : -a ≤ 0 := by
      simpa only [inner_neg_left, real_inner_comm x u, a] using h (-x) hx_neg
    exact ⟨a, neg_nonpos.mp hnega, sub_eq_zero.mp hv_zero⟩
  · rintro ⟨a, ha, rfl⟩ y hy
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ha hy

/-- At a point of norm less than one, every normal vector to the closed unit ball is zero. -/
private lemma eq_zero_of_mem_normalCone_closedUnitBall {x u : H} (hx : ‖x‖ < 1)
    (hu : u ∈ Set.normalCone (Metric.closedBall (0 : H) 1) x) : u = 0 := by
  have hx_ball : x ∈ Metric.closedBall (0 : H) 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.le
  have h := (mem_normalCone_iff_inner_nonpos_on_tangentCone
    (convex_closedBall (0 : H) 1) hx_ball).mp hu
  rw [tangentCone_closedUnitBall_eq_univ hx] at h
  have hu_sq : ‖u‖ ^ 2 ≤ 0 := by
    simpa only [real_inner_self_eq_norm_sq] using h u (Set.mem_univ u)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])

/-- At a point `x` of norm one, the normal cone of the closed unit ball is the ray of
nonnegative scalar multiples of `x`. -/
public theorem normalCone_closedUnitBall_eq_ray {x : H} (hx : ‖x‖ = 1) :
    Set.normalCone (Metric.closedBall (0 : H) 1) x = Set.Ici (0 : ℝ) • ({x} : Set H) := by
  ext u
  rw [mem_normalCone_closedUnitBall_iff hx, Set.mem_smul]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, x, Set.mem_singleton x, rfl⟩
  · rintro ⟨a, ha, y, hy, rfl⟩
    have hyx := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨a, ha, rfl⟩

/-- At a point of norm less than one, the normal cone of the closed unit ball is
the singleton containing zero. -/
public theorem normalCone_closedUnitBall_eq_singleton_zero {x : H} (hx : ‖x‖ < 1) :
    Set.normalCone (Metric.closedBall (0 : H) 1) x = ({0} : Set H) := by
  ext u
  rw [Set.mem_singleton_iff]
  constructor
  · exact eq_zero_of_mem_normalCone_closedUnitBall hx
  · rintro rfl
    apply Set.mem_normalCone_iff.mpr
    refine ⟨?_, fun z hz ↦ by simp⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.le

end Set
