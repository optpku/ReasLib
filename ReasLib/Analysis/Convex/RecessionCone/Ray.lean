/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Geometry.Convex.Cone.PositiveSpan
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
-/

/-!
# Recession cones of affine rays

The half-line parametrized by `t ↦ x + t • d` for `t ≥ 0` is nonempty and
convex. In real coordinate space its recession cone is the ray of nonnegative
multiples of `d`. In a real normed space a nonzero direction makes the
half-line unbounded.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 18.
-/

public section

/-- A half-line `{x + t • d | t ≥ 0}` is convex. -/
lemma convex_ray_image {E : Type*} [AddCommGroup E] [Module ℝ E] (x d : E) :
    Convex ℝ ((fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ)) := by
  have hconv : Convex ℝ (Set.Ici (0 : ℝ)) := by
    simpa using (convex_Ici (𝕜 := ℝ) (r := (0 : ℝ)))
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + d)
  have hconv' : Convex ℝ (f '' Set.Ici (0 : ℝ)) := hconv.affine_image f
  have hEq :
      f '' Set.Ici (0 : ℝ) =
        (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
    ext y
    constructor
    · intro hy
      rcases hy with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp [f, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc]
    · intro hy
      rcases hy with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp [f, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc]
  simpa [hEq] using hconv'

/-- A half-line `{x + t • d | t ≥ 0}` is nonempty. -/
lemma ray_image_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E] (x d : E) :
    ((fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ)).Nonempty := by
  refine ⟨x, ⟨0, ?_, by simp⟩⟩
  exact (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))

/-- The recession cone of a half-line is the nonnegative ray of its direction. -/
lemma rayRecessionCone_ray_image_eq_rayNonneg_singleton {n : ℕ} (x d : Fin n → ℝ) :
    Set.rayRecessionCone ℝ ((fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ)) =
      rayNonneg n ({d} : Set (Fin n → ℝ)) := by
  ext y
  constructor
  · intro hy
    have hx : x ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
      refine ⟨0, by simp, by simp⟩
    have hy' : x + (1 : ℝ) • y ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) :=
      Set.mem_rayRecessionCone_iff.mp hy hx 1 zero_le_one
    have hy'' : x + y ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
      simpa using hy'
    rcases hy'' with ⟨t, ht, hEq⟩
    have hEq' : y = t • d := by
      exact (add_left_cancel hEq).symm
    exact ⟨d, by simp, t, ht, hEq'⟩
  · intro hy
    rcases hy with ⟨x', hx', t, ht, rfl⟩
    have hx'' : x' = d := by
      simpa using hx'
    subst x'
    apply Set.mem_rayRecessionCone_iff.mpr
    intro z hz s hs
    rcases hz with ⟨u, hu, rfl⟩
    refine ⟨u + s * t, ?_, ?_⟩
    · exact add_nonneg hu (mul_nonneg hs ht)
    · simp [smul_smul, add_smul, add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm,
        mul_assoc]

/-- A nonzero ray `{x + t • d | t ≥ 0}` is unbounded. -/
lemma not_isBounded_ray_image_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x d : E} (hd : d ≠ 0) :
    ¬ Bornology.IsBounded ((fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ)) := by
  intro hbounded
  rcases (Metric.isBounded_iff_subset_closedBall (c := x)).1 hbounded with ⟨r, hr⟩
  have hxmem : x ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
    refine ⟨0, by simp, by simp⟩
  have hr_nonneg : 0 ≤ r := by
    have hxball : x ∈ Metric.closedBall x r := hr hxmem
    have : dist x x ≤ r := (Metric.mem_closedBall).1 hxball
    simpa using this
  have hnorm_pos : 0 < ‖d‖ := (norm_pos_iff.mpr hd)
  have hnorm_ne : ‖d‖ ≠ 0 := ne_of_gt hnorm_pos
  let t : ℝ := r / ‖d‖ + 1
  have ht : 0 ≤ t := by
    have : 0 ≤ r / ‖d‖ := div_nonneg hr_nonneg (le_of_lt hnorm_pos)
    exact add_nonneg this (by norm_num)
  have ht_mem : t ∈ Set.Ici (0 : ℝ) := ht
  have hx_t : x + t • d ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := ⟨t, ht_mem, rfl⟩
  have hxball : x + t • d ∈ Metric.closedBall x r := hr hx_t
  have hdist_le : dist (x + t • d) x ≤ r := (Metric.mem_closedBall).1 hxball
  have hdist_eq : dist (x + t • d) x = t * ‖d‖ := by
    calc
      dist (x + t • d) x = ‖t • d‖ := by
        simp [dist_eq_norm, add_sub_cancel_left]
      _ = t * ‖d‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hdist_gt : r < dist (x + t • d) x := by
    have ht_mul : t * ‖d‖ = r + ‖d‖ := by
      dsimp [t]
      field_simp [hnorm_ne]
    have : r < r + ‖d‖ := by linarith [hnorm_pos]
    simpa [hdist_eq, ht_mul] using this
  exact (not_lt_of_ge hdist_le hdist_gt)
