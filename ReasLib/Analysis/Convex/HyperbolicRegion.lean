/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The reciprocal epigraph and a nonclosed Minkowski sum

The first-quadrant region `x₁ x₂ ≥ 1` is the closed convex epigraph of the
reciprocal on the positive real ray. Its pointed conic hull is the open
positive quadrant together with the origin. The epigraph is invariant under
addition of the nonnegative horizontal ray, while subtracting that ray
gives the open upper half-plane. Adding the whole horizontal axis also
gives the open upper half-plane, so two closed convex sets can have a
nonclosed Minkowski sum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 2.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 3.
-/

public section

namespace ReasLib.Analysis.Convex

open scoped Pointwise

/-- The horizontal axis in `ℝ²`, viewed as the set `ℝ × {0}`. -/
@[expose] def horizontalAxis : Set (ℝ × ℝ) :=
  (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)

/-- The first-quadrant region on or above the hyperbola `x₁ x₂ = 1`. -/
@[expose] def hyperbolicRegion : Set (ℝ × ℝ) :=
  (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∩ {x | 1 ≤ x.1 * x.2}

-- Proof sketch: unfold `horizontalAxis`; membership is definitionally the
-- vanishing of the second coordinate.
/-- Membership in the horizontal-axis set is equivalent to having second coordinate `0`. -/
theorem mem_horizontalAxis_iff (x : ℝ × ℝ) :
    x ∈ horizontalAxis ↔ x.2 = 0 := by
  -- Unfolding the product-set definition reduces membership to the second-coordinate condition.
  simp [horizontalAxis]

-- Proof sketch: unfold `hyperbolicRegion`; membership is exactly the
-- conjunction of first-quadrant inequalities and the product lower bound.
/-- Membership in the positive-product region means lying in the first quadrant with product at
least `1`. -/
theorem mem_hyperbolicRegion_iff (x : ℝ × ℝ) :
    x ∈ hyperbolicRegion ↔
      0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 1 ≤ x.1 * x.2 := by
  -- This is the product-set description of the first quadrant plus the product lower bound.
  rw [hyperbolicRegion, Set.mem_inter_iff, Set.mem_prod]
  simp [and_assoc]

/-- The epigraph in `ℝ²` of the reciprocal function `x ↦ 1 / x` on the positive real ray. -/
@[expose] def reciprocalEpigraph : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Set.Ioi (0 : ℝ) ∧ 1 / x.1 ≤ x.2}

/-- A point belongs to the reciprocal epigraph if and only if its first coordinate is positive
and its second coordinate lies on or above the graph `x₂ = 1 / x₁`. -/
theorem mem_reciprocalEpigraph_iff (x : ℝ × ℝ) :
    x ∈ reciprocalEpigraph ↔ 0 < x.1 ∧ x.2 ≥ 1 / x.1 := by
  simp [reciprocalEpigraph]

/-- The second-coordinate image of the reciprocal epigraph on the positive real ray is exactly
the positive real ray. -/
theorem snd_image_reciprocalEpigraph :
    Prod.snd '' reciprocalEpigraph = Set.Ioi (0 : ℝ) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_reciprocalEpigraph_iff p).1 hp with ⟨hp₁, hp₂⟩
    exact lt_of_lt_of_le (one_div_pos.mpr hp₁) hp₂
  · intro hx
    have hmem : (1 / x, x) ∈ reciprocalEpigraph := by
      -- At the first coordinate `1 / x`, the reciprocal lower bound is attained.
      refine (mem_reciprocalEpigraph_iff (1 / x, x)).2 ?_
      constructor
      · exact one_div_pos.mpr hx
      · simp
    exact ⟨(1 / x, x), hmem, rfl⟩

/-- The pointed conic hull of the reciprocal epigraph on the positive real ray is the open
positive quadrant together with the origin. -/
theorem conicHull_reciprocalEpigraph_eq_quadrant_or_origin :
    (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪ ({0} : Set (ℝ × ℝ)) := by
  let positiveQuadrantOrOrigin : PointedCone ℝ (ℝ × ℝ) :=
    PointedCone.ofConeComb
      ({x : ℝ × ℝ | x = 0 ∨ 0 < x.1 ∧ 0 < x.2})
      ⟨0, Or.inl rfl⟩
      (fun x hx y hy a ha b hb ↦ by
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact Or.inl (by simp)
          · rcases eq_or_lt_of_le hb with rfl | hb
            · exact Or.inl (by simp)
            · exact Or.inr (by
                simpa using And.intro (mul_pos hb hy.1) (mul_pos hb hy.2))
        · rcases hy with rfl | hy
          · rcases eq_or_lt_of_le ha with rfl | ha
            · exact Or.inl (by simp)
            · exact Or.inr (by
                simpa using And.intro (mul_pos ha hx.1) (mul_pos ha hx.2))
          · rcases eq_or_lt_of_le ha with rfl | ha
            · rcases eq_or_lt_of_le hb with rfl | hb
              · exact Or.inl (by simp)
              · exact Or.inr (by
                  simpa using And.intro (mul_pos hb hy.1) (mul_pos hb hy.2))
            · rcases eq_or_lt_of_le hb with rfl | hb
              · exact Or.inr (by
                  simpa using And.intro (mul_pos ha hx.1) (mul_pos ha hx.2))
              · exact Or.inr
                  ⟨add_pos (mul_pos ha hx.1) (mul_pos hb hy.1),
                    add_pos (mul_pos ha hx.2) (mul_pos hb hy.2)⟩)
  have hHull :
      PointedCone.hull ℝ reciprocalEpigraph ≤ positiveQuadrantOrOrigin := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    have hy' := (mem_reciprocalEpigraph_iff y).1 hy
    exact Or.inr ⟨hy'.1, lt_of_lt_of_le (one_div_pos.mpr hy'.1) hy'.2⟩
  ext x
  constructor
  · intro hx
    rcases hHull hx with rfl | hx
    · exact Or.inr (by simp)
    · exact Or.inl (by simpa using hx)
  · rintro (hx | rfl)
    · have hx : 0 < x.1 ∧ 0 < x.2 := by simpa using hx
      let r : ℝ := Real.sqrt (x.1 * x.2)
      have hr_pos : 0 < r := by
        dsimp [r]
        exact Real.sqrt_pos.2 (mul_pos hx.1 hx.2)
      let y : ℝ × ℝ := (x.1 / r, x.2 / r)
      have hy_mem : y ∈ reciprocalEpigraph := by
        refine (mem_reciprocalEpigraph_iff y).2 ?_
        constructor
        · dsimp [y]
          exact div_pos hx.1 hr_pos
        · dsimp [y]
          have hr_sq : r ^ 2 = x.1 * x.2 := by
            dsimp [r]
            rw [Real.sq_sqrt (mul_nonneg hx.1.le hx.2.le)]
          have hInv : 1 / (x.1 / r) = r / x.1 := by
            field_simp [hr_pos.ne', hx.1.ne']
          rw [hInv]
          have hEq : r ^ 2 / x.1 = x.2 := by
            field_simp [hx.1.ne']
            nlinarith [hr_sq]
          have hdiv : r / x.1 ≤ x.2 / r := by
            rw [le_div_iff₀ hr_pos]
            have hmul : r / x.1 * r = r ^ 2 / x.1 := by
              field_simp [hx.1.ne']
            rw [hmul]
            exact hEq.le
          exact hdiv
      have hy_hull : y ∈ (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) :=
        PointedCone.subset_hull hy_mem
      have hx_eq : x = r • y := by
        ext <;> dsimp [y] <;> field_simp [hr_pos.ne']
      rw [hx_eq]
      exact (PointedCone.hull ℝ reciprocalEpigraph).smul_mem hr_pos.le hy_hull
    · exact (PointedCone.hull ℝ reciprocalEpigraph).zero_mem

/-- A point belongs to the pointed conic hull of the reciprocal epigraph on the positive real
ray if and only if it is the origin or both of its coordinates are strictly positive. -/
theorem mem_conicHull_reciprocalEpigraph_iff (x : ℝ × ℝ) :
    x ∈ (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) ↔
      x = 0 ∨ 0 < x.1 ∧ 0 < x.2 := by
  rw [conicHull_reciprocalEpigraph_eq_quadrant_or_origin]
  simp [or_comm]

/-- The convex hull of the reciprocal epigraph on the positive real ray together with the
origin is the underlying set of the pointed conic hull of the epigraph. -/
theorem convexHull_insert_zero_reciprocalEpigraph :
    convexHull ℝ (insert (0 : ℝ × ℝ) reciprocalEpigraph) =
      (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact convexHull_min
      (Set.insert_subset (PointedCone.hull ℝ reciprocalEpigraph).zero_mem
        PointedCone.subset_hull)
      (PointedCone.hull ℝ reciprocalEpigraph).convex
  · have hzero : (0 : ℝ × ℝ) ∈ convexHull ℝ (insert (0 : ℝ × ℝ) reciprocalEpigraph) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    intro x hx
    rcases (mem_conicHull_reciprocalEpigraph_iff x).1 hx with rfl | ⟨hx₁, hx₂⟩
    · exact hzero
    · let t : ℝ := min 1 (Real.sqrt (x.1 * x.2))
      have hsqrt : 0 < Real.sqrt (x.1 * x.2) := Real.sqrt_pos.2 (mul_pos hx₁ hx₂)
      have ht : 0 < t := lt_min zero_lt_one hsqrt
      have ht_sq : t ^ 2 ≤ x.1 * x.2 := by
        rw [← Real.sq_sqrt (mul_pos hx₁ hx₂).le]
        exact (sq_le_sq₀ ht.le hsqrt.le).2 (min_le_right _ _)
      let y : ℝ × ℝ := (x.1 / t, x.2 / t)
      have hy : y ∈ reciprocalEpigraph := by
        refine (mem_reciprocalEpigraph_iff y).2 ⟨div_pos hx₁ ht, ?_⟩
        change 1 / (x.1 / t) ≤ x.2 / t
        rw [div_le_iff₀ (div_pos hx₁ ht), div_mul_div_comm]
        exact (le_div_iff₀ (mul_pos ht ht)).2 (by
          simpa only [one_mul, pow_two, mul_comm] using ht_sq)
      have hx_eq : x = t • y := by
        apply Prod.ext
        · change x.1 = t * (x.1 / t)
          exact (mul_div_cancel₀ x.1 ht.ne').symm
        · change x.2 = t * (x.2 / t)
          exact (mul_div_cancel₀ x.2 ht.ne').symm
      rw [hx_eq]
      exact (convex_convexHull ℝ _).smul_mem_of_zero_mem hzero
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hy)) ⟨ht.le, min_le_left _ _⟩

/-- The closed half-axis in `ℝ²` given by the product of the nonnegative real ray with `{0}`. -/
@[expose] def nonnegativeHorizontalRay : Set (ℝ × ℝ) :=
  Set.Ici (0 : ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)

/-- A point belongs to the nonnegative horizontal ray if and only if its first coordinate is
nonnegative and its second coordinate vanishes. -/
theorem mem_nonnegativeHorizontalRay_iff (x : ℝ × ℝ) :
    x ∈ nonnegativeHorizontalRay ↔ 0 ≤ x.1 ∧ x.2 = 0 := by
  simp [nonnegativeHorizontalRay]

/-- Subtracting the nonnegative horizontal ray from the reciprocal epigraph gives exactly
the open upper half-plane. -/
theorem reciprocalEpigraph_sub_nonnegativeHorizontalRay :
    reciprocalEpigraph - nonnegativeHorizontalRay = {x : ℝ × ℝ | 0 < x.2} := by
  apply Set.ext
  intro y
  change y ∈ reciprocalEpigraph - nonnegativeHorizontalRay ↔ 0 < y.2
  constructor
  · intro hy
    rcases Set.mem_sub.mp hy with ⟨x, hx, r, hr, rfl⟩
    rcases (mem_reciprocalEpigraph_iff x).mp hx with ⟨hx1, hx2⟩
    rcases (mem_nonnegativeHorizontalRay_iff r).mp hr with ⟨_, hr2⟩
    simpa only [Prod.snd_sub, hr2, sub_zero] using (one_div_pos.mpr hx1).trans_le hx2
  · intro hy
    let t : ℝ := max y.1 (1 / y.2)
    have ht_left : y.1 ≤ t := le_max_left _ _
    have ht_right : 1 / y.2 ≤ t := le_max_right _ _
    have ht_pos : 0 < t := (one_div_pos.mpr hy).trans_le ht_right
    refine Set.mem_sub.mpr ⟨(t, y.2), ?_, (t - y.1, 0), ?_, ?_⟩
    · exact (mem_reciprocalEpigraph_iff (t, y.2)).mpr
        ⟨ht_pos, (one_div_le ht_pos hy).mpr ht_right⟩
    · exact (mem_nonnegativeHorizontalRay_iff (t - y.1, 0)).mpr
        ⟨sub_nonneg.mpr ht_left, rfl⟩
    · apply Prod.ext
      · change t - (t - y.1) = y.1
        ring
      · exact sub_zero y.2

/-- The reciprocal epigraph is invariant under Minkowski addition by the nonnegative
horizontal ray. -/
theorem reciprocalEpigraph_add_nonnegativeHorizontalRay :
    reciprocalEpigraph + nonnegativeHorizontalRay = reciprocalEpigraph := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    rcases Set.mem_add.mp hy with ⟨x, hx, r, hr, rfl⟩
    rcases (mem_reciprocalEpigraph_iff x).mp hx with ⟨hx1, hx2⟩
    rcases (mem_nonnegativeHorizontalRay_iff r).mp hr with ⟨hr1, hr2⟩
    refine (mem_reciprocalEpigraph_iff (x + r)).mpr ⟨add_pos_of_pos_of_nonneg hx1 hr1, ?_⟩
    have hmono : 1 / (x.1 + r.1) ≤ 1 / x.1 :=
      one_div_le_one_div_of_le hx1 (le_add_of_nonneg_right hr1)
    simpa only [Prod.snd_add, Prod.fst_add, hr2, add_zero] using hmono.trans hx2
  · intro hy
    refine Set.mem_add.mpr ⟨y, hy, 0, ?_, add_zero y⟩
    exact (mem_nonnegativeHorizontalRay_iff 0).mpr ⟨le_rfl, rfl⟩

/-- The first-quadrant region with coordinate product at least `1` is the epigraph of the
reciprocal function on the positive real ray. -/
theorem hyperbolicRegion_eq_reciprocalEpigraph : hyperbolicRegion = reciprocalEpigraph := by
  ext x
  rw [mem_hyperbolicRegion_iff, mem_reciprocalEpigraph_iff]
  constructor
  · rintro ⟨hx₁, _, hprod⟩
    have hxpos : 0 < x.1 := by
      rcases hx₁.eq_or_lt with hzero | hpos
      · rw [← hzero, zero_mul] at hprod
        exact (not_le_of_gt zero_lt_one hprod).elim
      · exact hpos
    exact ⟨hxpos, (div_le_iff₀ hxpos).2 (by simpa only [mul_comm] using hprod)⟩
  · rintro ⟨hxpos, hrecip⟩
    have hypos : 0 < x.2 := (one_div_pos.mpr hxpos).trans_le hrecip
    refine ⟨hxpos.le, hypos.le, ?_⟩
    simpa only [mul_comm] using (div_le_iff₀ hxpos).1 hrecip

-- Proof sketch: identify the set as the zero-level set of the continuous map
-- `x ↦ x.2`.
/-- The horizontal axis is a closed subset of `ℝ²`. -/
theorem isClosed_horizontalAxis :
    IsClosed horizontalAxis := by
  -- `ℝ × {0}` is the product of two closed sets.
  simpa [horizontalAxis] using
    (isClosed_univ : IsClosed (Set.univ : Set ℝ)).prod isClosed_singleton

-- Proof sketch: this set is a linear subspace, hence convex.
/-- The horizontal axis is convex. -/
theorem convex_horizontalAxis :
    Convex ℝ horizontalAxis := by
  -- `ℝ × {0}` is the product of two convex sets.
  simpa [horizontalAxis] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).prod (convex_singleton (0 : ℝ))

-- Proof sketch: write the region as the intersection of the closed first quadrant with the closed
-- superlevel set of the continuous map `x ↦ x.1 * x.2`.
/-- The positive-product region is closed in `ℝ²`. -/
theorem isClosed_hyperbolicRegion :
    IsClosed hyperbolicRegion := by
  have hquadrant : IsClosed ((Set.Ici (0 : ℝ) : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    exact isClosed_Ici.prod isClosed_Ici
  have hprod :
      IsClosed {x : ℝ × ℝ | 1 ≤ x.1 * x.2} := by
    simpa using isClosed_le continuous_const (continuous_fst.mul continuous_snd)
  -- The region is the intersection of the closed first quadrant with a closed superlevel set.
  simpa [hyperbolicRegion] using hquadrant.inter hprod

/-- The epigraph of the reciprocal function on the positive real ray is closed in `ℝ²`. -/
theorem isClosed_reciprocalEpigraph : IsClosed reciprocalEpigraph := by
  rw [← hyperbolicRegion_eq_reciprocalEpigraph]
  exact isClosed_hyperbolicRegion

/-- The epigraph of the reciprocal function on the positive real ray is sequentially closed
in `ℝ²`. -/
theorem isSeqClosed_reciprocalEpigraph : IsSeqClosed reciprocalEpigraph :=
  isClosed_reciprocalEpigraph.isSeqClosed

/-- Every point in the positive-product region has strictly positive
second coordinate. -/
private lemma hyperbolicRegion_snd_pos (x : ℝ × ℝ)
    (hx : x ∈ hyperbolicRegion) :
    0 < x.2 := by
  rcases (mem_hyperbolicRegion_iff x).1 hx with
    ⟨hx1, hx2, hxprod⟩
  -- The product bound rules out `x.2 = 0`, while first-quadrant membership gives `x.2 ≥ 0`.
  by_contra h_not_pos
  have hx2eq : x.2 = 0 := by
    linarith
  nlinarith [hxprod, hx1, hx2eq]

/-- For two points in the region, the two mixed coordinate products sum to at least `2`. -/
private lemma hyperbolicRegion_cross_term_two_le
    (x y : ℝ × ℝ)
    (hx : x ∈ hyperbolicRegion)
    (hy : y ∈ hyperbolicRegion) :
    2 ≤ x.1 * y.2 + y.1 * x.2 := by
  rcases (mem_hyperbolicRegion_iff x).1 hx with
    ⟨hx1, hx2, hxprod⟩
  rcases (mem_hyperbolicRegion_iff y).1 hy with
    ⟨hy1, hy2, hyprod⟩
  have hcross_prod : 1 ≤ (x.1 * y.2) * (y.1 * x.2) := by
    calc
      1 = (1 : ℝ) * 1 := by simp
      _ ≤ (x.1 * x.2) * (y.1 * y.2) :=
        mul_le_mul hxprod hyprod zero_le_one (zero_le_one.trans hxprod)
      _ = (x.1 * y.2) * (y.1 * x.2) := by ring
  have hleft_nonneg : 0 ≤ x.1 * y.2 := mul_nonneg hx1 hy2
  have hright_nonneg : 0 ≤ y.1 * x.2 := mul_nonneg hy1 hx2
  have hsquare : 0 ≤ (x.1 * y.2 - (y.1 * x.2)) ^ 2 := sq_nonneg _
  -- Apply AM-GM in polynomial form to the two nonnegative mixed terms.
  by_contra! hlt
  have hsum_nonneg := add_nonneg hleft_nonneg hright_nonneg
  have hsum_sq := mul_lt_mul_of_pos_right hlt
    (show 0 < x.1 * y.2 + y.1 * x.2 + 2 by linarith)
  nlinarith only [hsum_sq, hsquare, hcross_prod]

-- Proof sketch: use the standard convexity argument for the epigraph of `x ↦ 1 / x` on the
-- positive ray, equivalently an arithmetic-geometric-mean estimate.
/-- The positive-product region is convex. -/
theorem convex_hyperbolicRegion :
    Convex ℝ hyperbolicRegion := by
  intro x hx y hy a b ha hb hab
  rcases (mem_hyperbolicRegion_iff x).1 hx with
    ⟨hx1, hx2, hxprod⟩
  rcases (mem_hyperbolicRegion_iff y).1 hy with
    ⟨hy1, hy2, hyprod⟩
  rw [mem_hyperbolicRegion_iff]
  refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1),
    add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2), ?_⟩
  have hcross :
      2 ≤ x.1 * y.2 + y.1 * x.2 :=
    hyperbolicRegion_cross_term_two_le x y hx hy
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
  have ha_sq_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
  have hb_sq_nonneg : 0 ≤ b ^ 2 := sq_nonneg b
  -- Expand the product of the convex-combination coordinates and bound each summand below.
  calc
    1 = a ^ 2 * 1 + (a * b) * 2 + b ^ 2 * 1 := by
      calc
        1 = (a + b) ^ 2 := by rw [hab, one_pow]
        _ = _ := by ring
    _ ≤ a ^ 2 * (x.1 * x.2)
          + (a * b) * (x.1 * y.2 + y.1 * x.2)
          + b ^ 2 * (y.1 * y.2) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hxprod ha_sq_nonneg)
          (mul_le_mul_of_nonneg_left hcross hab_nonneg))
        (mul_le_mul_of_nonneg_left hyprod hb_sq_nonneg)
    _ = (a * x.1 + b * y.1) * (a * x.2 + b * y.2) := by
      ring

/-- The epigraph of the reciprocal function on the positive real ray is convex. -/
theorem convex_reciprocalEpigraph : Convex ℝ reciprocalEpigraph := by
  rw [← hyperbolicRegion_eq_reciprocalEpigraph]
  exact convex_hyperbolicRegion

/-- Every point in the open upper half-plane splits as a point on the
horizontal axis plus a point in the positive-product region. -/
private lemma upperHalfPlane_subset_horizontalAxis_add_hyperbolicRegion (p : ℝ × ℝ)
    (hp : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    p ∈ horizontalAxis + hyperbolicRegion := by
  rcases p with ⟨a, b⟩
  rcases Set.mem_prod.mp hp with ⟨_, hb_mem⟩
  rw [Set.mem_Ioi] at hb_mem
  rw [Set.mem_add]
  have hb_ne : b ≠ 0 := ne_of_gt hb_mem
  have hrecip_mul : b⁻¹ * b = 1 := by
    simpa [one_div] using one_div_mul_cancel hb_ne
  have haxis : (a - 1 / b, 0) ∈ horizontalAxis := by
    -- The first summand lies on the horizontal axis by construction.
    simp [mem_horizontalAxis_iff]
  have hregion : (1 / b, b) ∈ hyperbolicRegion := by
    -- The second summand lies in the region because `b > 0` and `(1 / b) * b = 1`.
    rw [mem_hyperbolicRegion_iff]
    refine ⟨le_of_lt (one_div_pos.mpr hb_mem), le_of_lt hb_mem, ?_⟩
    simp [one_div, hrecip_mul]
  have hsum : (a - 1 / b, 0) + (1 / b, b) = (a, b) := by
    -- The first coordinates sum to `a` and the second coordinates sum to `b`.
    simp
  exact ⟨(a - 1 / b, 0), haxis, (1 / b, b), hregion, hsum⟩

/-- Every point in the Minkowski sum has strictly positive second
coordinate. -/
private lemma horizontalAxis_add_hyperbolicRegion_subset_upperHalfPlane (p : ℝ × ℝ)
    (hp : p ∈ horizontalAxis + hyperbolicRegion) :
    p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  rcases Set.mem_add.mp hp with ⟨c, hc, d, hd, rfl⟩
  rw [Set.mem_prod, Set.mem_Ioi]
  constructor
  · simp
  · have hd2 : 0 < d.2 :=
      hyperbolicRegion_snd_pos d hd
    rw [mem_horizontalAxis_iff] at hc
    -- Adding a horizontal-axis point leaves the second coordinate unchanged.
    simpa [hc] using hd2

-- Proof sketch: for `b > 0`, decompose `(a, b)` as `(a - 1 / b, 0) + (1 / b, b)`, and conversely
-- observe that every point of the Minkowski sum has strictly positive second coordinate because
-- every point of the positive-product region does, yielding exactly `Set.univ ×ˢ Set.Ioi 0`.
/-- For `C = ℝ × {0}` and
`D = {(ξ₁, ξ₂) ∈ ℝ² | 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ 1 ≤ ξ₁ * ξ₂}`, the Minkowski sum is the open upper
half-plane `ℝ × ℝ_{++}`, i.e. `Set.univ ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem horizontalAxis_add_hyperbolicRegion :
    horizontalAxis + hyperbolicRegion =
      Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  ext p
  constructor
  · exact horizontalAxis_add_hyperbolicRegion_subset_upperHalfPlane p
  · exact upperHalfPlane_subset_horizontalAxis_add_hyperbolicRegion p

-- Proof sketch: rewrite the sum using `horizontalAxis_add_hyperbolicRegion` and use that
-- `Set.univ ×ˢ Set.Ioi (0 : ℝ)` is open as the product of the open sets `Set.univ` and `Set.Ioi 0`.
/-- The Minkowski sum of the horizontal axis and the hyperbolic region is open in `ℝ²`. -/
theorem isOpen_horizontalAxis_add_hyperbolicRegion :
    IsOpen
      (horizontalAxis + hyperbolicRegion) :=
  by
  -- Rewrite the sum as the open upper half-plane.
  rw [horizontalAxis_add_hyperbolicRegion]
  simpa using isOpen_univ.prod isOpen_Ioi

-- Proof sketch: combine `horizontalAxis_add_hyperbolicRegion` with the fact that the
-- open upper half-plane is not closed in `ℝ²`.
/-- The Minkowski sum of the horizontal axis and the hyperbolic region is not closed. -/
theorem not_isClosed_horizontalAxis_add_hyperbolicRegion :
    ¬ IsClosed
      (horizontalAxis + hyperbolicRegion) :=
  by
  intro hClosed
  have hclosure :
      closure
          (horizontalAxis
            + hyperbolicRegion) =
        (Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ) := by
    -- The closure of the open upper half-plane is the closed upper half-plane.
    rw [horizontalAxis_add_hyperbolicRegion, closure_prod_eq, closure_univ, closure_Ioi]
  have horigin_closure :
      ((0 : ℝ), (0 : ℝ)) ∈
        closure
          (horizontalAxis
            + hyperbolicRegion) := by
    rw [hclosure]
    simp
  have horigin :
      ((0 : ℝ), (0 : ℝ)) ∈
        horizontalAxis + hyperbolicRegion := by
    rw [← hClosed.closure_eq]
    exact horigin_closure
  have horigin_not :
      ((0 : ℝ), (0 : ℝ)) ∉
        horizontalAxis + hyperbolicRegion := by
    rw [horizontalAxis_add_hyperbolicRegion]
    simp
  exact horigin_not horigin

end ReasLib.Analysis.Convex
