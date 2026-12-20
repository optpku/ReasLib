/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.RecessionCone.Topology
public import ReasLib.Analysis.Convex.FunctionClosure
import Mathlib.Analysis.LocallyConvex.Basic

/-!
# Sublevels of a convex gauge

For a closed convex absorbent set containing the origin, the sublevel of its
gauge at a positive height is the corresponding dilate of the set. In a normed
space the zero set of the gauge is the ray recession cone. On finite real
coordinate spaces these formulas also give lower semicontinuity of the gauge,
which is convex as an extended-real function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

open scoped Pointwise

/-- The gauge sublevel at a strictly positive scale is the corresponding dilate of a
closed convex absorbent set containing zero. -/
theorem gauge_sublevel_eq_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hzero : (0 : E) ∈ C)
    (habs : Absorbent ℝ C) {r : ℝ} (hr : 0 < r) :
    {x | gauge C x ≤ r} = r • C := by
  apply Set.Subset.antisymm
  · intro x hx
    change gauge C x ≤ r at hx
    have hunit : gauge C (r⁻¹ • x) ≤ 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul]
      simpa only [mul_one] using (inv_mul_le_iff₀ hr).2 (by simpa only [mul_one] using hx)
    have hmem := mem_closure_of_gauge_le_one hconv hzero habs hunit
    rw [hclosed.closure_eq] at hmem
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).2 hmem
  · intro x hx
    exact gauge_le_of_mem hr.le hx

/-- The zero fiber of the gauge of a closed convex absorbent set containing zero is its
ray recession cone. -/
theorem gauge_zeroSet_eq_rayRecessionCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hzero : (0 : E) ∈ C) (habs : Absorbent ℝ C) :
    {x | gauge C x = 0} = Set.rayRecessionCone ℝ C := by
  apply Set.Subset.antisymm
  · intro x hx
    change gauge C x = 0 at hx
    apply halfline_mem_recessionCone ⟨0, hzero⟩ hclosed hconv (x0 := 0)
    intro t ht
    have hunit : t • x ∈ {y | gauge C y ≤ (1 : ℝ)} := by
      change gauge C (t • x) ≤ 1
      rw [gauge_smul_of_nonneg ht, hx, smul_zero]
      exact zero_le_one
    rw [gauge_sublevel_eq_smul hclosed hconv hzero habs one_pos, one_smul] at hunit
    simpa only [zero_add] using hunit
  · intro x hx
    change gauge C x = 0
    refine le_antisymm (le_of_forall_pos_le_add ?_) (gauge_nonneg x)
    intro r hr
    have hmem : r⁻¹ • x ∈ C := by
      simpa only [zero_add] using
        (Set.mem_rayRecessionCone_iff.mp hx hzero r⁻¹ (inv_nonneg.mpr hr.le))
    simpa only [zero_add] using
      gauge_le_of_mem hr.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).2 hmem)

private theorem absorbent_of_nonneg_smul_cover {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hconv : Convex ℝ C) (hzero : (0 : E) ∈ C)
    (hcover : ∀ x : E, ∃ r : ℝ, 0 ≤ r ∧ x ∈ (fun y => r • y) '' C) :
    Absorbent ℝ C := by
  have hlarge (x : E) : ∃ r : ℝ, ∀ c : ℝ, r ≤ c → 0 < c → x ∈ c • C := by
    obtain ⟨r, hr, y, hy, rfl⟩ := hcover x
    refine ⟨r, fun c hrc hc => (Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).2 ?_⟩
    rw [smul_smul, ← div_eq_inv_mul]
    exact hconv.smul_mem_of_zero_mem hzero hy
      ⟨div_nonneg hr hc.le, (div_le_one hc).2 hrc⟩
  intro x
  obtain ⟨r, hr⟩ := hlarge x
  obtain ⟨s, hs⟩ := hlarge (-x)
  refine Absorbs.of_norm ⟨max 1 (max r s), fun c hc => ?_⟩
  have hc1 : 1 ≤ ‖c‖ := (le_max_left _ _).trans hc
  have hcr : r ≤ ‖c‖ := ((le_max_left r s).trans (le_max_right (1 : ℝ) _)).trans hc
  have hcs : s ≤ ‖c‖ := ((le_max_right r s).trans (le_max_right (1 : ℝ) _)).trans hc
  rw [Set.singleton_subset_iff]
  rcases le_or_gt 0 c with hc0 | hc0
  · rw [Real.norm_of_nonneg hc0] at hc1 hcr
    exact hr c hcr (zero_lt_one.trans_le hc1)
  · rw [Real.norm_of_nonpos hc0.le] at hcs
    obtain ⟨y, hy, heq⟩ := Set.mem_smul_set.mp (hs (-c) hcs (neg_pos.mpr hc0))
    exact Set.mem_smul_set.mpr ⟨y, hy, neg_injective (by simpa only [neg_smul] using heq)⟩

/-- If a closed convex set in a finite real coordinate space contains zero and its
nonnegative dilates cover the space, its real gauge is convex and lower semicontinuous
as an extended-real function. Each strictly positive sublevel is the corresponding
dilate, and the zero fiber is the ray recession cone. -/
theorem closedConvexFunction_gauge_and_sublevels {n : Nat} {C : Set (Fin n → ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hzero : (0 : Fin n → ℝ) ∈ C)
    (hcover : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ x ∈ (fun y => r • y) '' C) :
    ERealFunction.ClosedConvexFunction (fun x => (gauge C x : EReal)) ∧
      (∀ r : ℝ, 0 < r → {x | gauge C x ≤ r} = r • C) ∧
      {x | gauge C x = 0} = Set.rayRecessionCone ℝ C := by
  have habs := absorbent_of_nonneg_smul_cover hconv hzero hcover
  have hlevel (r : ℝ) (hr : 0 < r) := gauge_sublevel_eq_smul hclosed hconv hzero habs hr
  have hzerofiber := gauge_zeroSet_eq_rayRecessionCone hclosed hconv hzero habs
  refine ⟨⟨?_, ?_⟩, hlevel, hzerofiber⟩
  · change Convex ℝ (epigraph Set.univ (fun x => (gauge C x : EReal)))
    intro p hp q hq a b ha hb _
    refine ⟨Set.mem_univ ((a • p + b • q).1), EReal.coe_le_coe_iff.mpr ?_⟩
    change gauge C (a • p.1 + b • q.1) ≤ a * p.2 + b * q.2
    have hp' : gauge C p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp.2
    have hq' : gauge C q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq.2
    calc
      gauge C (a • p.1 + b • q.1) ≤ gauge C (a • p.1) + gauge C (b • q.1) :=
        gauge_add_le hconv habs _ _
      _ = a * gauge C p.1 + b * gauge C q.1 := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
      _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
  · refine (lowerSemicontinuous_iff_isClosed_real_sublevelSets _).mpr fun r => ?_
    change IsClosed {x | (gauge C x : EReal) ≤ (r : EReal)}
    simp only [EReal.coe_le_coe_iff]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hempty : {x | gauge C x ≤ r} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hr.not_ge ((gauge_nonneg x).trans hx)
      rw [hempty]
      exact isClosed_empty
    · have hle : {x | gauge C x ≤ 0} = {x | gauge C x = 0} := by
        ext x
        exact ⟨fun hx => le_antisymm hx (gauge_nonneg x), le_of_eq⟩
      rw [hle, hzerofiber]
      exact recessionCone_isClosed_of_closed hclosed
    · rw [hlevel r hr]
      exact hclosed.smul_of_ne_zero hr.ne'
