/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Unbounded objectives and sublevel sets along recession rays

An affine upper bound with negative slope along a forward ray makes the objective
unbounded below. A horizontal upper bound keeps the ray in the same sublevel set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

@[expose] public section

open Set

universe u

namespace Function

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {f : E → ℝ} {x d : E}

/-- If the values of an objective along the forward ray from `x` in direction `d` have an
affine upper bound with negative slope `σ`, the range of the objective is unbounded below. -/
theorem not_bddBelow_range_of_negative_recession_ray
    {σ : ℝ} (hσ : σ < 0)
    (hray : ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x + t * σ) :
    ¬ BddBelow (Set.range f) := by
  rintro ⟨m, hm⟩
  let t : ℝ := (|f x - m| + 1) / (-σ)
  have hneg : 0 < -σ := neg_pos.mpr hσ
  have ht_nonneg : 0 ≤ t :=
    div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) hneg.le
  have hm_t : m ≤ f (x + t • d) :=
    hm ⟨x + t • d, rfl⟩
  have ht_eval : t * σ = -(|f x - m| + 1) := by
    calc
      t * σ = -(t * (-σ)) := by simp
      _ = -(|f x - m| + 1) := congrArg Neg.neg (div_mul_cancel₀ _ hneg.ne')
  have hltm : f x + t * σ < m := by
    have habs : f x - m ≤ |f x - m| := le_abs_self _
    linarith
  exact (not_lt_of_ge hm_t) (lt_of_le_of_lt (hray t ht_nonneg) hltm)

/-- If the objective along the forward ray from `x` in direction `d` never exceeds its value
at `x`, the entire ray lies in the weak sublevel set at `f x`. -/
theorem ray_mapsTo_sublevel_of_nonincreasing
    (hray : ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) :
    Set.MapsTo (fun t : ℝ ↦ x + t • d) (Set.Ici (0 : ℝ)) (f ⁻¹' Set.Iic (f x)) := by
  intro t ht
  exact hray t ht

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x d : E}

/-- In a real normed space, the weak sublevel set at `f x` is unbounded if the objective
along the forward ray from `x` in a nonzero direction `d` never exceeds `f x`. -/
theorem sublevel_not_bounded_of_nonzero_horizontal_ray
    (hd : d ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) :
    ¬ Bornology.IsBounded (f ⁻¹' Set.Iic (f x)) := by
  intro hbounded
  let ray : ℝ → E := fun t ↦ x + t • d
  have hray_mapsTo : Set.MapsTo ray (Set.Ici (0 : ℝ)) (f ⁻¹' Set.Iic (f x)) :=
    ray_mapsTo_sublevel_of_nonincreasing hray
  have himage_bounded : Bornology.IsBounded (ray '' Set.Ici (0 : ℝ)) :=
    hbounded.subset hray_mapsTo.image_subset
  obtain ⟨R, hR⟩ := himage_bounded.exists_norm_le
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hR_nonneg : 0 ≤ R := by
    have hzero_mem : ray 0 ∈ ray '' Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
    exact le_trans (norm_nonneg _) (hR _ hzero_mem)
  let t : ℝ := (R + ‖x‖ + 1) / ‖d‖
  have ht_nonneg : 0 ≤ t :=
    div_nonneg (add_nonneg (add_nonneg hR_nonneg (norm_nonneg _)) zero_le_one) hdnorm.le
  have ht_mem : ray t ∈ ray '' Set.Ici (0 : ℝ) := ⟨t, ht_nonneg, rfl⟩
  have hRt : ‖ray t‖ ≤ R := hR _ ht_mem
  have htd : t * ‖d‖ ≤ R + ‖x‖ := by
    have hsub : ‖t • d‖ ≤ ‖ray t‖ + ‖x‖ := by
      simpa [ray] using norm_sub_le (x + t • d) x
    calc
      t * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
      _ ≤ ‖ray t‖ + ‖x‖ := hsub
      _ ≤ R + ‖x‖ := add_le_add hRt le_rfl
  have ht_eval : t * ‖d‖ = R + ‖x‖ + 1 := div_mul_cancel₀ _ hdnorm.ne'
  linarith

/-- In a real normed space, the weak sublevel set at `f x` is infinite if the objective
along the forward ray from `x` in a nonzero direction `d` never exceeds `f x`. -/
theorem sublevel_infinite_of_nonzero_horizontal_ray
    (hd : d ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) :
    Set.Infinite (f ⁻¹' Set.Iic (f x)) := by
  intro hfinite
  exact sublevel_not_bounded_of_nonzero_horizontal_ray hd hray hfinite.isBounded

end

end Function
