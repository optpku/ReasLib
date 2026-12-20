/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import ReasLib.Analysis.Convex.NormalCone.InnerProduct

/-!
# Normal cones to coordinate orthants

At a point of the nonnegative orthant in real Euclidean space, an outward
normal is nonpositive on zero coordinates and vanishes on strictly positive
coordinates. For the nonpositive orthant the signs reverse. In real
`ℓ²`, the nonnegative orthant has the corresponding description by a
nonpositive normal and the coordinatewise relations `x i * v i = 0`.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

open scoped InnerProductSpace Pointwise

namespace Set

variable {N : ℕ}

/-- At a point `x` of the nonnegative orthant, the displacement inner products with `y` are
all nonpositive exactly when `y` is nonpositive at zero coordinates of `x` and vanishes at
strictly positive coordinates of `x`. -/
private lemma nonnegativeOrthant_displacement_inner_nonpos_iff
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ ξ i}) :
    (∀ z ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ ξ i}, ⟪z - x, y⟫_ℝ ≤ 0) ↔
      ∀ i : Fin N, (x i = 0 → y i ≤ 0) ∧ (0 < x i → y i = 0) := by
  constructor
  · intro hvar i
    -- Increasing just the i-th coordinate tests the sign of y at i.
    have hz_plus : x + EuclideanSpace.single i 1 ∈
        {ξ : EuclideanSpace ℝ (Fin N) | ∀ j, 0 ≤ ξ j} := by
      intro j
      change 0 ≤ x j + EuclideanSpace.single i (1 : ℝ) j
      by_cases hji : j = i
      · subst j
        simpa [PiLp.single_apply] using add_nonneg (hx i) zero_le_one
      · simpa [PiLp.single_apply, hji] using hx j
    have hy_nonpos : y i ≤ 0 := by
      simpa only [add_sub_cancel_left, EuclideanSpace.inner_single_left, map_one, one_mul] using
        hvar _ hz_plus
    refine ⟨fun _ ↦ hy_nonpos, fun hxi_pos ↦ le_antisymm hy_nonpos ?_⟩
    -- Clearing that coordinate forces complementary slackness when it is positive.
    have hz_clear : x - EuclideanSpace.single i (x i) ∈
        {ξ : EuclideanSpace ℝ (Fin N) | ∀ j, 0 ≤ ξ j} := by
      intro j
      change 0 ≤ x j - EuclideanSpace.single i (x i) j
      by_cases hji : j = i
      · subst j
        simp [PiLp.single_apply]
      · simpa [PiLp.single_apply, hji] using hx j
    have hmul : 0 ≤ x i * y i := by
      apply neg_nonpos.mp
      have hprobe := hvar _ hz_clear
      rw [sub_right_comm, sub_self, zero_sub, inner_neg_left, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real] at hprobe
      exact hprobe
    exact le_of_not_gt fun hy_neg ↦ (not_lt_of_ge hmul) (mul_neg_of_pos_of_neg hxi_pos hy_neg)
  · intro hcoord z hz
    -- Expand the inner product and bound each coordinate summand.
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [Real.inner_apply]
    change (z i - x i) * y i ≤ 0
    by_cases hxi : x i = 0
    · rw [hxi, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hz i) ((hcoord i).1 hxi)
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
      simp [(hcoord i).2 hxi_pos]

/-- At a point `x` of the nonpositive orthant, the displacement inner products with `y` are
all nonpositive exactly when `y` is nonnegative at zero coordinates of `x` and vanishes at
strictly negative coordinates of `x`. -/
private lemma nonpositiveOrthant_displacement_inner_nonpos_iff
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, ξ i ≤ 0}) :
    (∀ z ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, ξ i ≤ 0}, ⟪z - x, y⟫_ℝ ≤ 0) ↔
      ∀ i : Fin N, (x i = 0 → 0 ≤ y i) ∧ (x i < 0 → y i = 0) := by
  constructor
  · intro hvar i
    -- Decreasing just the i-th coordinate tests the sign of y at i.
    have hz_minus : x - EuclideanSpace.single i 1 ∈
        {ξ : EuclideanSpace ℝ (Fin N) | ∀ j, ξ j ≤ 0} := by
      intro j
      change x j - EuclideanSpace.single i (1 : ℝ) j ≤ 0
      by_cases hji : j = i
      · subst j
        have hsub : x i - 1 ≤ 0 := sub_nonpos.mpr ((hx i).trans zero_le_one)
        simpa [PiLp.single_apply] using hsub
      · simpa [PiLp.single_apply, hji] using hx j
    have hy_nonneg : 0 ≤ y i := by
      apply neg_nonpos.mp
      have hprobe := hvar _ hz_minus
      rw [sub_right_comm, sub_self, zero_sub, inner_neg_left, EuclideanSpace.inner_single_left,
        map_one, one_mul] at hprobe
      exact hprobe
    refine ⟨fun _ ↦ hy_nonneg, fun hxi_neg ↦ le_antisymm ?_ hy_nonneg⟩
    -- Clearing that coordinate forces complementary slackness when it is negative.
    have hz_clear : x - EuclideanSpace.single i (x i) ∈
        {ξ : EuclideanSpace ℝ (Fin N) | ∀ j, ξ j ≤ 0} := by
      intro j
      change x j - EuclideanSpace.single i (x i) j ≤ 0
      by_cases hji : j = i
      · subst j
        simp [PiLp.single_apply]
      · simpa [PiLp.single_apply, hji] using hx j
    have hmul : 0 ≤ x i * y i := by
      apply neg_nonpos.mp
      have hprobe := hvar _ hz_clear
      rw [sub_right_comm, sub_self, zero_sub, inner_neg_left, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real] at hprobe
      exact hprobe
    exact le_of_not_gt fun hy_pos ↦ (not_lt_of_ge hmul) (mul_neg_of_neg_of_pos hxi_neg hy_pos)
  · intro hcoord z hz
    -- Expand the inner product and bound each coordinate summand.
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [Real.inner_apply]
    change (z i - x i) * y i ≤ 0
    by_cases hxi : x i = 0
    · rw [hxi, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hz i) ((hcoord i).1 hxi)
    · have hxi_neg : x i < 0 := lt_of_le_of_ne (hx i) hxi
      simp [(hcoord i).2 hxi_neg]

/-- At a point `x` of the nonnegative orthant, a vector is normal exactly when its
coordinates are nonpositive where `x` vanishes and zero where `x` is strictly positive. -/
public theorem mem_normalCone_nonnegativeOrthant_iff {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ ξ i}) :
    y ∈ normalCone {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ ξ i} x ↔
      ∀ i : Fin N, (x i = 0 → y i ≤ 0) ∧ (0 < x i → y i = 0) := by
  rw [normalCone_of_mem hx]
  exact SupportFunction.support_function_primal_sub_singleton_le_zero_iff.trans
    (nonnegativeOrthant_displacement_inner_nonpos_iff hx)

/-- At a point `x` of the nonpositive orthant, a vector is normal exactly when its
coordinates are nonnegative where `x` vanishes and zero where `x` is strictly negative. -/
public theorem mem_normalCone_nonpositiveOrthant_iff {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, ξ i ≤ 0}) :
    y ∈ normalCone {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, ξ i ≤ 0} x ↔
      ∀ i : Fin N, (x i = 0 → 0 ≤ y i) ∧ (x i < 0 → y i = 0) := by
  rw [normalCone_of_mem hx]
  exact SupportFunction.support_function_primal_sub_singleton_le_zero_iff.trans
    (nonpositiveOrthant_displacement_inner_nonpos_iff hx)

universe u

variable {I : Type u}

/-- A vector belongs to the negative polar of the `ℓ²` positive orthant
exactly when all of its coordinates are nonpositive. -/
private theorem mem_negativePolar_lp_nonnegativeOrthant_iff (v : lp (fun _ : I ↦ ℝ) 2) :
    v ∈ (ProperCone.innerDual
      (- {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i}) :
        Set (lp (fun _ : I ↦ ℝ) 2)) ↔ ∀ i, v i ≤ 0 := by
  classical
  constructor
  · intro hv i
    -- Test the polar inequality on the `i`-th standard basis vector.
    have hsingle : lp.single 2 i (1 : ℝ) ∈
        {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i} := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [lp.single_apply_self] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa only [lp.single_apply_ne _ _ _ h] using (le_rfl : (0 : ℝ) ≤ 0)
    have hinner : ⟪lp.single 2 i (1 : ℝ), v⟫_ℝ ≤ 0 :=
      ProperCone.mem_innerDual_neg_iff.mp hv _ hsingle
    rw [lp.inner_single_left (𝕜 := ℝ) i (1 : ℝ) v] at hinner
    simpa only [Real.inner_apply, one_mul] using hinner
  · intro hv
    -- Expand the inner product into coordinate products and sum nonpositive terms.
    apply ProperCone.mem_innerDual_neg_iff.mpr
    intro x hx
    rw [lp.inner_eq_tsum]
    exact tsum_nonpos fun i ↦ by
      simpa only [Real.inner_apply] using
        mul_nonpos_of_nonneg_of_nonpos (hx i) (hv i)

/-- If `x` has nonnegative coordinates in real ℓ² and `v` belongs to the negative polar of
the positive orthant and is orthogonal to `x`, then every product `x i * v i` vanishes. -/
private theorem mul_eq_zero_of_lp_polar_mem_of_orthogonal
    {x v : lp (fun _ : I ↦ ℝ) 2} (hx : ∀ i, 0 ≤ x i)
    (hv : v ∈ (ProperCone.innerDual
      (- {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i}) :
        Set (lp (fun _ : I ↦ ℝ) 2)))
    (horth : v ∈ Set.orthogonalSet ({x} : Set (lp (fun _ : I ↦ ℝ) 2))) :
    ∀ i, x i * v i = 0 := by
  classical
  intro i
  have hv_nonpos := (mem_negativePolar_lp_nonnegativeOrthant_iff (v := v)).mp hv i
  have hxv_zero : ⟪x, v⟫_ℝ = 0 := by
    -- Read the singleton orthogonality condition at the point `x`.
    rw [Set.mem_orthogonalSet] at horth
    have hx_singleton : x ∈ ({x} : Set (lp (fun _ : I ↦ ℝ) 2)) := by
      simp
    exact horth x hx_singleton
  let y : lp (fun _ : I ↦ ℝ) 2 := x - (x i) • lp.single 2 i (1 : ℝ)
  have hy : y ∈
      {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i} := by
    -- Zeroing the `i`-th coordinate preserves membership in the positive orthant.
    intro j
    change 0 ≤ (x - x i • lp.single 2 i (1 : ℝ) : lp (fun _ : I ↦ ℝ) 2) j
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst j
      simp only [lp.single_apply_self, mul_one, sub_self, le_refl]
    · simpa only [lp.single_apply_ne _ _ _ hji, mul_zero, sub_zero] using hx j
  have hy_le : ⟪y, v⟫_ℝ ≤ 0 := by
    -- Apply the negative-polar inequality to the modified vector `y`.
    exact ProperCone.mem_innerDual_neg_iff.mp hv y hy
  have hy_eq : ⟪y, v⟫_ℝ = ⟪x, v⟫_ℝ - x i * v i := by
    -- The difference between `x` and `y` isolates the single coordinate product `x i * v i`.
    calc
      ⟪y, v⟫_ℝ = ⟪x - (x i) • lp.single 2 i (1 : ℝ), v⟫_ℝ := by
        rfl
      _ = ⟪x, v⟫_ℝ - ⟪(x i) • lp.single 2 i (1 : ℝ), v⟫_ℝ := by
        rw [inner_sub_left]
      _ = ⟪x, v⟫_ℝ - x i * ⟪lp.single 2 i (1 : ℝ), v⟫_ℝ := by
        rw [real_inner_smul_left]
      _ = ⟪x, v⟫_ℝ - x i * v i := by
        rw [lp.inner_single_left (𝕜 := ℝ) i (1 : ℝ) v]
        simp only [Real.inner_apply, one_mul]
  have hnonneg : 0 ≤ x i * v i := by
    -- Since `⟪y, v⟫ ≤ 0` and `⟪x, v⟫ = 0`, the isolated term must be nonnegative.
    rw [hy_eq, hxv_zero] at hy_le
    exact neg_nonpos.mp (by simpa only [zero_sub] using hy_le)
  have hnonpos : x i * v i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hx i) hv_nonpos
  exact le_antisymm hnonpos hnonneg

/-- At a point `x` of the positive orthant in `ℓ²(I)`, the normal cone consists
exactly of the vectors with nonpositive coordinates that satisfy the complementary-slackness
relations `x i * v i = 0` coordinatewise. -/
public theorem normalCone_lp_nonnegativeOrthant {x : lp (fun _ : I ↦ ℝ) 2}
    (hx : x ∈ {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i}) :
    Set.normalCone {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i} x =
      {v : lp (fun _ : I ↦ ℝ) 2 | ∀ i, v i ≤ 0 ∧ x i * v i = 0} := by
  classical
  let K : Set (lp (fun _ : I ↦ ℝ) 2) := {ξ : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ ξ i}
  have hK_cone : Set.IsPositiveCone K := by
    -- The positive orthant is stable under multiplication by positive scalars.
    rw [Set.isPositiveCone_iff_eq_pos_smul]
    refine subset_antisymm ?_ ?_
    · intro y hy
      have hone : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
        simp
      have hone_smul : (1 : ℝ) • y = y := by
        simp
      exact Set.mem_smul.mpr ⟨1, hone, y, hy, hone_smul⟩
    · intro y hy
      rcases Set.mem_smul.mp hy with ⟨a, ha, z, hz, rfl⟩
      intro i
      change 0 ≤ (a • z) i
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg ha.le (hz i)
  have hK_convex : Convex ℝ K := by
    -- Coordinatewise nonnegativity is preserved by convex combinations.
    intro y hy z hz a b ha hb _ i
    change 0 ≤ (a • y + b • z) i
    simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
      add_nonneg (mul_nonneg ha (hy i)) (mul_nonneg hb (hz i))
  have hnormal : Set.normalCone K x =
      (ProperCone.innerDual (-K) : Set (lp (fun _ : I ↦ ℝ) 2)) ∩
        Set.orthogonalSet ({x} : Set (lp (fun _ : I ↦ ℝ) 2)) := by
    -- The normal cone of a convex cone is the intersection of its negative polar and the
    -- orthogonal set of the base point.
    exact Set.normalCone_eq_innerDual_neg_inter_orthogonalSet hK_cone hK_convex hx
  change Set.normalCone K x = _
  rw [hnormal]
  ext v
  constructor
  · intro hv
    -- Unpack the normal cone into polar and orthogonality conditions, then translate each one.
    rcases hv with ⟨hv_neg, hv_orth⟩
    intro i
    constructor
    · exact (mem_negativePolar_lp_nonnegativeOrthant_iff (v := v)).mp hv_neg i
    · exact mul_eq_zero_of_lp_polar_mem_of_orthogonal hx hv_neg hv_orth i
  · intro hv
    -- Rebuild the polar condition from coordinatewise nonpositivity and the orthogonality from the
    -- coordinatewise vanishing products.
    refine ⟨?_, ?_⟩
    · exact (mem_negativePolar_lp_nonnegativeOrthant_iff (v := v)).mpr fun i ↦ (hv i).1
    · rw [Set.mem_orthogonalSet]
      intro y hy
      have hyx : y = x := by
        simpa using hy
      rw [hyx]
      rw [lp.inner_eq_tsum]
      calc
        ∑' i, ⟪x i, v i⟫_ℝ = ∑' i, 0 := by
          refine tsum_congr fun i ↦ ?_
          simpa only [Real.inner_apply] using (hv i).2
        _ = 0 := tsum_zero

end Set
