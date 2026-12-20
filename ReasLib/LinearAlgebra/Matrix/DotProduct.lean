/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Dot products in finite coordinates

These lemmas compute how a real dot product changes under a coordinate swap and
how it simplifies for coefficients that are constant on two blocks or supported
at a single coordinate. A vanishing sum of nonnegative weighted slacks forces
each slack with positive weight to vanish.

The module also gives continuity with one factor fixed, nonnegativity of the
self-dot product over an ordered ring, and an upper bound in terms of the sup norm
and the sum of absolute coordinates. A real dot-product equation can be written
as a pair of weak inequalities, pointwise or for a whole family of equations.
-/

open scoped BigOperators Matrix

public section

/-- Swapping the coordinates `i` and `j` of `x` changes its dot product with `c` by
the rank-one term `(c i - c j) * (x j - x i)`. -/
lemma dotProduct_comp_swap_sub_eq {n : ℕ} (c x : Fin n → ℝ) (i j : Fin n) :
    c ⬝ᵥ (x ∘ Equiv.swap i j) - c ⬝ᵥ x = (c i - c j) * (x j - x i) := by
  classical
  by_cases hij : i = j
  · -- If the swap is trivial, both sides vanish immediately.
    subst hij
    simp
  · have hswap_reindex :
        ∑ k : Fin n, c k * (x ∘ Equiv.swap i j) k =
          ∑ k : Fin n, c (Equiv.swap i j k) * x k := by
      -- Reindex the swapped sum through the involutive permutation `swap i j`.
      simpa [Function.comp_apply] using
        (Equiv.sum_comp (e := Equiv.swap i j)
          (g := fun k : Fin n ↦ c k * x (Equiv.swap i j k))).symm
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := by simp
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)) := by simp
    have hj_mem_erase : j ∈ (Finset.univ.erase i : Finset (Fin n)) := by
      simp [Finset.mem_erase, hij, eq_comm]
    have hswap_rest :
        Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c (Equiv.swap i j k) * x k) =
          Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c k * x k) := by
      -- Away from `i` and `j`, the swap fixes every index.
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk_ne_j : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk_ne_i : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Equiv.swap_apply_of_ne_of_ne hk_ne_i hk_ne_j]
    have hswap_sum :
        ∑ k : Fin n, c (Equiv.swap i j k) * x k =
          c j * x i + c i * x j +
            Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c k * x k) := by
      -- Split off the two swapped coordinates; on the remaining indices the swap is the identity.
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi_mem]
      rw [Finset.sdiff_singleton_eq_erase]
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj_mem_erase]
      rw [Finset.sdiff_singleton_eq_erase]
      rw [hswap_rest]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, add_assoc]
    have hplain_sum :
        ∑ k : Fin n, c k * x k =
          c i * x i + c j * x j +
            Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c k * x k) := by
      -- The unswapped dot product has the same common remainder after the same
      -- two-coordinate split.
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi_mem]
      rw [Finset.sdiff_singleton_eq_erase]
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj_mem_erase]
      rw [Finset.sdiff_singleton_eq_erase]
      ring
    -- After the common remainder cancels, only the two-coordinate rank-one contribution remains.
    calc
      c ⬝ᵥ (x ∘ Equiv.swap i j) - c ⬝ᵥ x
          = (∑ k : Fin n, c (Equiv.swap i j k) * x k) - ∑ k : Fin n, c k * x k := by
              rw [dotProduct, dotProduct, hswap_reindex]
      _ = (c j * x i + c i * x j +
            Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c k * x k)) -
            (c i * x i + c j * x j +
              Finset.sum ((Finset.univ.erase i).erase j) (fun k ↦ c k * x k)) := by
              rw [hswap_sum, hplain_sum]
      _ = (c i - c j) * (x j - x i) := by
              ring

/-- A dot product with coefficients `lam` on `K` and `mu` on its complement equals `mu`
times the total coordinate sum plus `(lam - mu)` times the sum over `K`. -/
lemma dot_two_block_coefficients_eq {n : ℕ} (K : Finset (Fin n)) (lam mu : ℝ)
    (x : Fin n → ℝ) :
    (fun i ↦ if i ∈ K then lam else mu) ⬝ᵥ x =
      mu * ∑ i, x i + (lam - mu) * ∑ i ∈ K, x i := by
  classical
  calc
    (fun i ↦ if i ∈ K then lam else mu) ⬝ᵥ x = ∑ i, (if i ∈ K then lam else mu) * x i := by
      simp [dotProduct]
    _ = ∑ i, (mu + if i ∈ K then lam - mu else 0) * x i := by
      -- Rewrite the two blockwise coefficients as the baseline `mu` plus the `K`-correction.
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hiK : i ∈ K
      · simp [hiK]
      · simp [hiK]
    _ = ∑ i, (mu * x i + (if i ∈ K then lam - mu else 0) * x i) := by
      -- Distribute the rewritten coefficient across `x i`.
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    _ = ∑ i, mu * x i + ∑ i, (if i ∈ K then lam - mu else 0) * x i := by
      rw [Finset.sum_add_distrib]
    _ = mu * ∑ i, x i + ∑ i, (if i ∈ K then lam - mu else 0) * x i := by
      rw [← Finset.mul_sum]
    _ = mu * ∑ i, x i + ∑ i ∈ K, (lam - mu) * x i := by
      congr 1
      calc
        ∑ i, (if i ∈ K then lam - mu else 0) * x i
            = ∑ i, if i ∈ K then (lam - mu) * x i else 0 := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                by_cases hiK : i ∈ K <;> simp [hiK]
        _ = ∑ i ∈ K, (lam - mu) * x i := by
          refine
            (Finset.sum_ite_mem (s := Finset.univ) (t := K)
              (f := fun i ↦ (lam - mu) * x i)).trans ?_
          simp
    _ = mu * ∑ i, x i + (lam - mu) * ∑ i ∈ K, x i := by
      have hmul : ∑ i ∈ K, (lam - mu) * x i = (lam - mu) * ∑ i ∈ K, x i := by
        rw [Finset.mul_sum]
      rw [hmul]

/-- If `a ≤ b` and the weighted slack `u ⬝ᵥ (fun r ↦ b r - a r)` vanishes for
nonnegative weights `u`, then `a r = b r` at each coordinate with positive weight. -/
lemma eq_of_positive_dotProduct_sub_eq_zero
    {m : ℕ}
    (u a b : Fin m → ℝ)
    (hu_nonneg : 0 ≤ u)
    (hab : a ≤ b)
    (hsum : u ⬝ᵥ (fun r : Fin m ↦ b r - a r) = 0)
    {r : Fin m}
    (hr : 0 < u r) :
    a r = b r := by
  have hsum' : ∑ s : Fin m, u s * (b s - a s) = 0 := by
    simpa [dotProduct] using hsum
  have hterm_zero :
      ∀ s ∈ Finset.univ, u s * (b s - a s) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hsum'
    intro s _hs
    exact mul_nonneg (hu_nonneg s) (sub_nonneg.mpr (hab s))
  have hsub_zero : b r - a r = 0 := by
    exact (mul_eq_zero.mp (hterm_zero r (Finset.mem_univ r))).resolve_left (ne_of_gt hr)
  exact (sub_eq_zero.mp hsub_zero).symm

/-- A coefficient vector supported only at `j` evaluates by the single
coordinate formula `d ⬝ᵥ x = d j * x j`. -/
lemma dotProduct_eq_mul_of_single_coordinate
    {n : ℕ} (j : Fin n) (d x : Fin n → ℝ)
    (hsupport : ∀ k : Fin n, k ≠ j → d k = 0) :
    d ⬝ᵥ x = d j * x j := by
  -- Replace `d` by the singleton vector with the same `j`th coefficient.
  have hd_eq : d = Pi.single j (d j) := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk, hsupport k hk]
  calc
    d ⬝ᵥ x = Pi.single j (d j) ⬝ᵥ x := by rw [← hd_eq]
    _ = d j * x j := single_dotProduct (v := x) (d j) j

/-- The dot product with a fixed vector is continuous. -/
lemma continuous_dotProduct_const {ι : Type*} [Fintype ι] (x : ι → Real) :
    Continuous (fun xStar : ι → Real => x ⬝ᵥ xStar) := by
  classical
  -- `dotProduct x xStar = ∑ i, x i * xStar i`.
  simpa [dotProduct] using
    (continuous_finsetSum Finset.univ
      (f := fun i : ι => fun xStar : ι → Real => x i * xStar i)
      (fun i _hi => continuous_const.mul (continuous_apply i)))

/-- The self-dot product of a vector over a linearly ordered ring is nonnegative. -/
lemma dotProduct_self_nonneg {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsOrderedRing R] (v : ι → R) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The dot product is bounded above by the sup norm of the first vector times
the sum of the absolute coordinates of the second. -/
lemma dotProduct_le_norm_mul_sum_abs {n : ℕ} (x y : Fin n → ℝ) :
    dotProduct x y ≤ ‖x‖ * (Finset.univ.sum fun i : Fin n => |y i|) := by
  calc
    dotProduct x y ≤ |dotProduct x y| := le_abs_self _
    _ ≤ Finset.univ.sum (fun i : Fin n => |x i * y i|) :=
      Finset.abs_sum_le_sum_abs (fun i : Fin n => x i * y i) Finset.univ
    _ ≤ Finset.univ.sum (fun i : Fin n => ‖x‖ * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f := x) i)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
    _ = ‖x‖ * (Finset.univ.sum fun i : Fin n => |y i|) := by rw [Finset.mul_sum]

/-- A real dot-product equation is equivalent to weak inequalities with opposite
coefficient vectors and opposite right-hand sides. -/
theorem dotProduct_eq_iff_le_and_neg_le {n : ℕ} (x c : Fin n → ℝ) (r : ℝ) :
    x ⬝ᵥ c = r ↔ x ⬝ᵥ c ≤ r ∧ x ⬝ᵥ (-c) ≤ -r := by
  rw [dotProduct_neg, neg_le_neg_iff]
  exact le_antisymm_iff

/-- A family of linear equations is equivalent to the two families of weak inequalities
obtained by bounding each dot product and its negation. -/
theorem forall_dotProduct_eq_iff_le_and_neg_le {n : ℕ} {ι : Type}
    (b : ι → Fin n → ℝ) (β : ι → ℝ) (x : Fin n → ℝ) :
    (∀ i, x ⬝ᵥ b i = β i) ↔
      (∀ i, x ⬝ᵥ b i ≤ β i) ∧ (∀ i, x ⬝ᵥ (-b i) ≤ -β i) := by
  constructor
  · intro h
    exact ⟨fun i => ((dotProduct_eq_iff_le_and_neg_le x (b i) (β i)).1 (h i)).1,
      fun i => ((dotProduct_eq_iff_le_and_neg_le x (b i) (β i)).1 (h i)).2⟩
  · rintro ⟨h₁, h₂⟩ i
    exact (dotProduct_eq_iff_le_and_neg_le x (b i) (β i)).2 ⟨h₁ i, h₂ i⟩
