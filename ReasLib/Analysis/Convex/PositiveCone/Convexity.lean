/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Span.Defs
public import ReasLib.Analysis.Convex.PositiveCone
public import ReasLib.Analysis.Convex.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Convexity and addition of positive cones

A positive cone is convex exactly when it is closed under addition.
Conversely, a convex set containing zero is a positive cone exactly when
it is closed under addition.

Adding the nonnegative ray through a point of a convex positive cone
leaves the cone unchanged. Adding the full line through that point gives
the conical hull of the cone translated by the negative of the point.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

open Set
open scoped Pointwise

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

-- Proof sketch: for the forward implication, use the standard pointwise characterization of
-- convexity with coefficients `1 / 2` and `1 / 2`, then rescale by the cone property to pass from
-- midpoint closure to full additivity; for the reverse implication, combine additivity with the
-- cone scaling law to show closure under all positive convex combinations.
/-- A strictly positive cone in a real vector space is convex exactly when it is closed
under pointwise addition. -/
public theorem Set.IsPositiveCone.convex_iff_add_subset {C : Set X} (hC_cone : Set.IsPositiveCone C) :
    Convex ℝ C ↔ C + C ⊆ C := by
  constructor
  · intro hC_convex
    intro z hz
    rcases Set.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
    have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ C := by
      -- Convexity gives midpoint closure for any two points in `C`.
      exact (convex_iff_add_mem.1 hC_convex) hx hy (by positivity) (by positivity) (by norm_num)
    have hsum : (2 : ℝ) • (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∈ C := by
      -- The cone law rescales the midpoint back to the full sum `x + y`.
      exact hC_cone.smul_subset (by positivity) (Set.smul_mem_smul_set hmid)
    simpa [smul_add, smul_smul] using hsum
  · intro hAdd
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    by_cases ha_zero : a = 0
    · subst ha_zero
      have hb_one : b = 1 := by linarith
      subst hb_one
      simpa using hy
    by_cases hb_zero : b = 0
    · subst hb_zero
      have ha_one : a = 1 := by linarith
      subst ha_one
      simpa using hx
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ ha_zero h.symm
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ hb_zero h.symm
    -- Positive scalar closure from the cone hypothesis reduces convexity to additive closure.
    exact hAdd (Set.add_mem_add
      (hC_cone.smul_subset ha_pos (Set.smul_mem_smul_set hx))
      (hC_cone.smul_subset hb_pos (Set.smul_mem_smul_set hy)))

-- Proof sketch: if `C` is a cone then part (1) gives additive closure. Conversely, assume
-- convexity, `0 ∈ C`, and `C + C ⊆ C`; use additive closure to get closure under natural-number
-- multiples, then combine convexity with the presence of `0` to obtain closure under positive
-- dilations, yielding the textbook cone condition.
/-- A convex subset of a real vector space containing zero is a strictly positive cone
exactly when it is closed under pointwise addition. -/
public theorem Convex.isCone_iff_add_subset {C : Set X} (hC_convex : Convex ℝ C) (h0C : (0 : X) ∈ C) :
    Set.IsPositiveCone C ↔ C + C ⊆ C := by
  constructor
  · intro hC_cone
    -- Reuse part (1) once convexity is already known.
    exact (Set.IsPositiveCone.convex_iff_add_subset hC_cone).1 hC_convex
  · intro hAdd
    rw [Set.isPositiveCone_iff_eq_pos_smul]
    refine Subset.antisymm ?_ ?_
    · intro x hx
      exact Set.mem_smul.mpr ⟨1, by simp, x, hx, by simp⟩
    · intro x hx
      rcases Set.mem_smul.mp hx with ⟨a, ha, y, hy, rfl⟩
      exact Convex.smul_mem_of_zero_mem_add_subset hC_convex h0C hAdd hy ha.le

/-- Adding the nonnegative ray through a point of a convex positive cone leaves the cone unchanged. -/
public theorem Set.add_nonneg_ray_eq_self_of_mem {K : Set X} (hK_cone : IsPositiveCone K)
    (hK_convex : Convex ℝ K) {x : X} (hx : x ∈ K) :
    K + (Set.Ici (0 : ℝ) • ({x} : Set X)) = K := by
  ext z
  constructor
  · rintro hz
    rcases Set.mem_add.mp hz with ⟨y, hy, w, hw, rfl⟩
    rcases Set.mem_smul.mp hw with ⟨a, ha, v, hv, rfl⟩
    have hvx : v = x := Set.mem_singleton_iff.mp hv
    subst v
    by_cases hzero : a = 0
    · simpa [hzero] using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      have hax : a • x ∈ K := hK_cone.smul_subset ha_pos (Set.smul_mem_smul_set hx)
      exact (hK_cone.convex_iff_add_subset.mp hK_convex) (Set.add_mem_add hy hax)
  · intro hz
    -- The ray contains zero even if the cone itself does not.
    have hzero : (0 : X) ∈ Set.Ici (0 : ℝ) • ({x} : Set X) :=
      Set.mem_smul.mpr ⟨0, by simp, x, Set.mem_singleton x, zero_smul ℝ x⟩
    exact Set.mem_add.mpr ⟨z, hz, 0, hzero, add_zero z⟩

/-- For a point `x` of a convex positive cone `K`, the sum of `K` and the line through `x`
consists exactly of the points in strictly positive dilates of the translate `K - {x}`. -/
public theorem Set.mem_add_line_iff_exists_pos_smul_sub_singleton {K : Set X}
    (hK_cone : IsPositiveCone K) (hK_convex : Convex ℝ K) {x z : X} (hx : x ∈ K) :
    z ∈ K + (ℝ ∙ x : Set X) ↔ ∃ a : ℝ, 0 < a ∧ z ∈ a • (K - ({x} : Set X)) := by
  constructor
  · intro hz
    rcases Set.mem_add.mp hz with ⟨y, hy, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨b, rfl⟩
    -- This choice makes both coefficients of the cone elements strictly positive.
    let a : ℝ := |b| + 1
    have ha : 0 < a := by positivity
    have hba : 0 < b + a := by
      dsimp [a]
      linarith [neg_abs_le b]
    let v : X := (1 / a) • y + ((b + a) / a) • x
    have hy_scaled : (1 / a) • y ∈ K :=
      hK_cone.smul_subset (div_pos one_pos ha) (Set.smul_mem_smul_set hy)
    have hx_scaled : ((b + a) / a) • x ∈ K :=
      hK_cone.smul_subset (div_pos hba ha) (Set.smul_mem_smul_set hx)
    have hv : v ∈ K :=
      (hK_cone.convex_iff_add_subset.mp hK_convex) (Set.add_mem_add hy_scaled hx_scaled)
    refine ⟨a, ha, Set.mem_smul_set.mpr ⟨v - x, Set.sub_mem_sub hv (Set.mem_singleton x), ?_⟩⟩
    have hy_coeff : a * (1 / a) = 1 := by field_simp [ha.ne']
    have hx_coeff : a * ((b + a) / a) = b + a := by field_simp [ha.ne']
    calc
      a • (v - x) = y + ((b + a) • x - a • x) := by
        dsimp only [v]
        rw [smul_sub, smul_add, smul_smul, smul_smul, hy_coeff, hx_coeff, one_smul,
          add_sub_assoc]
      _ = y + b • x := by rw [← sub_smul, add_sub_cancel_right]
  · rintro ⟨a, ha, hz⟩
    rcases Set.mem_smul_set.mp hz with ⟨v, hv, rfl⟩
    rcases Set.mem_sub.mp hv with ⟨y, hy, w, hw, rfl⟩
    have hwx : w = x := Set.mem_singleton_iff.mp hw
    subst w
    -- A dilated displacement is the sum of a cone element and a line element.
    refine Set.mem_add.mpr ⟨a • y, hK_cone.smul_subset ha (Set.smul_mem_smul_set hy),
      (-a) • x, Submodule.mem_span_singleton.mpr ⟨-a, rfl⟩, ?_⟩
    simp [sub_eq_add_neg]
