/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.PairwisePacking
public import ReasLib.Optimization.IntegerProgramming.LiftProject
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed binary slices and full-coordinate lift-and-project closures of pairwise packing
polyhedra. -/

open scoped BigOperators

public section

namespace PairwisePacking

variable {n : ℕ}

/-- The fixed-slice relaxation attached to a `k`-subset `J` records
nonnegativity together with the inequalities `∑_{j ∈ J} x_j + x_a + x_b ≤ 1` for distinct
indices outside `J`. -/
@[expose] def pairRelaxation
    (n : ℕ)
    (J : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin n, 0 ≤ x i) ∧
      ∀ a b : Fin n, a ∉ J → b ∉ J → a ≠ b → J.sum x + x a + x b ≤ 1}

/-- Membership in `pairRelaxation n J` is exactly nonnegativity together with the
outside-pair inequalities `∑_{j ∈ J} x_j + x_a + x_b ≤ 1`. -/
theorem mem_pairRelaxation_iff
    {J : Finset (Fin n)}
    {x : Fin n → ℝ} :
    x ∈ pairRelaxation n J ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ a b : Fin n, a ∉ J → b ∉ J → a ≠ b → J.sum x + x a + x b ≤ 1 :=
  Iff.rfl

/-- There are two distinct indices outside `J` whenever
`J.card + 2 ≤ n`. -/
private lemma exists_two_outside_indices
    {J : Finset (Fin n)}
    (hJroom : J.card + 2 ≤ n) :
    ∃ a b : Fin n, a ∉ J ∧ b ∉ J ∧ a ≠ b := by
  have hcompl : 1 < Jᶜ.card := by
    have hcard : Jᶜ.card = n - J.card := by
      simpa using (Finset.card_compl (s := J))
    rw [hcard]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcompl
  exact ⟨a, b, by simpa using ha, by simpa using hb, hab⟩

/-- Every outside index has a distinct partner outside `J` whenever
`J.card + 2 ≤ n`. -/
private lemma exists_outside_partner
    {J : Finset (Fin n)}
    (hJroom : J.card + 2 ≤ n)
    {a : Fin n}
    (ha : a ∉ J) :
    ∃ b : Fin n, b ∉ J ∧ b ≠ a := by
  have hcompl : 1 < Jᶜ.card := by
    have hcard : Jᶜ.card = n - J.card := by
      simpa using (Finset.card_compl (s := J))
    rw [hcard]
    omega
  have ha_compl : a ∈ Jᶜ := Finset.mem_compl.mpr ha
  have herase_pos : 0 < (Jᶜ.erase a).card := by
    have hcard := Finset.card_erase_add_one ha_compl
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp herase_pos
  exact ⟨b, Finset.mem_compl.mp (Finset.mem_of_mem_erase hb), Finset.ne_of_mem_erase hb⟩

/-- The origin belongs to every binary slice of the pairwise packing polyhedron. -/
lemma zero_mem_binarySlice
    (J : Finset (Fin n)) :
    (0 : Fin n → ℝ) ∈
      binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J := by
  -- The zero vector satisfies the pairwise packing polyhedron and every required binary condition.
  rw [mem_binary_prefix_points_on_subset_iff, PairwisePacking.mem_polyhedron_iff]
  simp

/-- Every coordinate unit vector belongs to every binary slice of the pairwise packing
polyhedron. -/
lemma single_mem_binarySlice
    (J : Finset (Fin n))
    (j : Fin n) :
    Pi.single j (1 : ℝ) ∈
      binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J := by
  -- Unit vectors satisfy the pairwise packing polyhedron, and their `J`-coordinates are automatically
  -- binary.
  rw [mem_binary_prefix_points_on_subset_iff, PairwisePacking.mem_polyhedron_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Pi.single_eq_of_ne hij]
    · intro a b hab
      by_cases haj : a = j
      · subst haj
        simp [Pi.single_eq_of_ne (ne_of_gt hab)]
      · by_cases hbj : b = j
        · subst hbj
          simp [Pi.single_eq_of_ne (ne_of_lt hab)]
        · simp [Pi.single_eq_of_ne haj, Pi.single_eq_of_ne hbj]
  · intro i hiJ
    by_cases hij : i = j
    · right
      subst hij
      simp
    · left
      simp [Pi.single_eq_of_ne hij]

/-- The fixed-slice relaxation is convex because its defining
nonnegativity and outside-pair inequalities are preserved by convex combinations. -/
lemma convex_pairRelaxation
    (J : Finset (Fin n)) :
    Convex ℝ (pairRelaxation n J) := by
  intro x hx y hy a c ha hc hac
  rw [mem_pairRelaxation_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · -- Coordinatewise nonnegativity is stable under convex combinations.
    intro i
    simp [Pi.add_apply, Pi.smul_apply, add_nonneg, mul_nonneg, ha, hc, hx.1 i, hy.1 i]
  · -- The outside-pair inequalities combine linearly as well.
    intro i j hiJ hjJ hij
    have hsum :
        J.sum (a • x + c • y) = a * J.sum x + c * J.sum y := by
      simp [Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
    calc
      J.sum (a • x + c • y) + (a • x + c • y) i + (a • x + c • y) j
          = a * (J.sum x + x i + x j) + c * (J.sum y + y i + y j) := by
              rw [hsum]
              simp [Pi.add_apply, Pi.smul_apply]
              ring
      _ ≤ a * 1 + c * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hx.2 i j hiJ hjJ hij) ha)
              (mul_le_mul_of_nonneg_left (hy.2 i j hiJ hjJ hij) hc)
      _ = 1 := by
            linarith

/-- The outside-pair inequalities force `∑_{j ∈ J} x_j ≤ 1` whenever
there are at least two indices outside `J`. -/
private lemma sum_le_one_of_mem_pairRelaxation
    {J : Finset (Fin n)}
    {x : Fin n → ℝ}
    (hx : x ∈ pairRelaxation n J)
    (hJroom : J.card + 2 ≤ n) :
    J.sum x ≤ 1 := by
  rw [mem_pairRelaxation_iff] at hx
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_outside_indices hJroom
  -- Use one outside pair and discard its nonnegative coordinates.
  have hpair : J.sum x + x a + x b ≤ 1 := hx.2 a b ha hb hab
  linarith [hx.1 a, hx.1 b, hpair]

/-- Any nonnegative vector supported on `J` with total `J`-mass `1`
is a convex combination of the unit vectors indexed by `J`, hence belongs to the binary-slice
convex hull. -/
private lemma supported_mem_convexHull_binarySlice
    (J : Finset (Fin n))
    {x : Fin n → ℝ}
    (hx_nonneg : ∀ i : Fin n, 0 ≤ x i)
    (hx_outside : ∀ i : Fin n, i ∉ J → x i = 0)
    (hx_sum : J.sum x = 1) :
    x ∈ convexHull ℝ
      (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) := by
  classical
  -- Use the `J`-indexed unit vectors as the barycentric generators.
  refine mem_convexHull_of_exists_fintype
    (w := fun i : {i : Fin n // i ∈ J} ↦ x i.1)
    (z := fun i : {i : Fin n // i ∈ J} ↦ (Pi.single i.1 (1 : ℝ) : Fin n → ℝ))
    ?_ ?_ ?_ ?_
  · intro i
    exact hx_nonneg i.1
  · calc
      ∑ i : {i : Fin n // i ∈ J}, x i.1 = J.sum x := by
            simpa using (Finset.sum_attach J (fun i : Fin n ↦ x i))
      _ = 1 := hx_sum
  · intro i
    exact single_mem_binarySlice J i.1
  · -- The weighted unit-vector sum recovers the original vector on and off `J`.
    ext k
    by_cases hk : k ∈ J
    · let kk : {i : Fin n // i ∈ J} := ⟨k, hk⟩
      rw [Finset.sum_apply, Finset.sum_eq_single kk]
      · simp [kk]
      · intro i _ hik
        have hik' : i.1 ≠ k := by
          intro hEq
          apply hik
          exact Subtype.ext (by simpa [kk] using hEq)
        rw [Pi.smul_apply]
        simp [hik']
      · intro hkk
        exact (hkk (by simp [kk])).elim
    · have hsum_zero :
          (∑ i : {i : Fin n // i ∈ J}, x i.1 • Pi.single i.1 (1 : ℝ)) k = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero ?_
        intro i _
        have hik : i.1 ≠ k := by
          intro hEq
          exact hk (by simpa [hEq] using i.2)
        rw [Pi.smul_apply]
        simp [hik]
      simpa [hx_outside k hk] using hsum_zero

/-- If at least two indices lie outside `J` and the mass on `J` is less than one, a point
of the outside-pair relaxation gives a binary slice point by zeroing the coordinates on `J`
and dividing the other coordinates by the remaining mass. -/
private lemma normalizedRemainder_mem_binarySlice
    {J : Finset (Fin n)}
    {x : Fin n → ℝ}
    (hx : x ∈ pairRelaxation n J)
    (hJroom : J.card + 2 ≤ n)
    (hs : J.sum x < 1) :
    (fun i : Fin n ↦ if i ∈ J then 0 else x i / (1 - J.sum x)) ∈
      binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J := by
  rw [mem_binary_prefix_points_on_subset_iff, PairwisePacking.mem_polyhedron_iff]
  rw [mem_pairRelaxation_iff] at hx
  have hden : 0 < 1 - J.sum x := by
    linarith
  have houtside_bound :
      ∀ a : Fin n, a ∉ J → x a ≤ 1 - J.sum x := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := exists_outside_partner hJroom ha
    have hpair : J.sum x + x a + x b ≤ 1 := hx.2 a b ha hb hba.symm
    linarith [hx.1 b, hpair]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · -- All normalized coordinates are nonnegative.
      intro i
      by_cases hiJ : i ∈ J
      · simp [hiJ]
      · simp [hiJ, div_nonneg (hx.1 i) hden.le]
    · -- Mixed pairs use the one-coordinate outside bound; outside pairs use the defining pair
      -- inequality directly.
      intro i j hij
      by_cases hiJ : i ∈ J
      · by_cases hjJ : j ∈ J
        · simp [hiJ, hjJ]
        · have hj_bound : x j ≤ 1 - J.sum x := houtside_bound j hjJ
          have hratio : x j / (1 - J.sum x) ≤ 1 := by
            rw [div_le_iff₀ hden]
            linarith
          simpa [hiJ, hjJ] using hratio
      · by_cases hjJ : j ∈ J
        · have hi_bound : x i ≤ 1 - J.sum x := houtside_bound i hiJ
          have hratio : x i / (1 - J.sum x) ≤ 1 := by
            rw [div_le_iff₀ hden]
            linarith
          simpa [hiJ, hjJ, add_comm] using hratio
        · have hpair : J.sum x + x i + x j ≤ 1 := hx.2 i j hiJ hjJ hij.ne
          have hratio : x i / (1 - J.sum x) + x j / (1 - J.sum x) ≤ 1 := by
            rw [← add_div]
            rw [div_le_iff₀ hden]
            linarith
          simpa [hiJ, hjJ] using hratio
  · -- The normalized remainder is zero on `J`.
    intro i hiJ
    left
    simp [hiJ]

/-- If at least two indices lie outside `J`, every point of the outside-pair relaxation
lies in the convex hull of the pairwise packing points binary on `J`. -/
private lemma mem_convexHull_binarySlice_of_mem_pairRelaxation
    {J : Finset (Fin n)}
    {x : Fin n → ℝ}
    (hx : x ∈ pairRelaxation n J)
    (hJroom : J.card + 2 ≤ n) :
    x ∈ convexHull ℝ
      (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) := by
  have ⟨hx_nonneg, hx_pair⟩ := mem_pairRelaxation_iff.mp hx
  let s : ℝ := J.sum x
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg fun i _ ↦ hx_nonneg i
  have hs_le : s ≤ 1 := by
    simpa [s] using sum_le_one_of_mem_pairRelaxation hx hJroom
  by_cases hs_zero : s = 0
  · -- When the `J`-mass is zero, the normalized remainder is just `x` itself.
    have hy_mem :
        (fun i : Fin n ↦ if i ∈ J then 0 else x i / (1 - J.sum x)) ∈
          binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J := by
      apply normalizedRemainder_mem_binarySlice hx hJroom
      dsimp [s] at hs_zero ⊢
      linarith [hs_le]
    have hx_eq :
        x = fun i : Fin n ↦ if i ∈ J then 0 else x i / (1 - J.sum x) := by
      ext i
      by_cases hiJ : i ∈ J
      · have hxi_le : x i ≤ J.sum x := by
          exact Finset.single_le_sum (fun j _ ↦ hx_nonneg j) hiJ
        have hxi_zero : x i = 0 := by
          dsimp [s] at hs_zero
          have hxi_nonpos : x i ≤ 0 := by
            linarith
          exact le_antisymm hxi_nonpos (hx_nonneg i)
        simp [hiJ, hxi_zero]
      · dsimp [s] at hs_zero
        simp [hiJ, hs_zero]
    rw [hx_eq]
    exact subset_convexHull ℝ _ hy_mem
  · by_cases hs_one : s = 1
    · -- Full `J`-mass forces every outside coordinate to vanish, so `x` is already a convex
      -- combination of the `J`-unit vectors.
      have hx_outside : ∀ i : Fin n, i ∉ J → x i = 0 := by
        intro i hiJ
        obtain ⟨b, hb, hbi⟩ := exists_outside_partner hJroom hiJ
        have hpair : J.sum x + x i + x b ≤ 1 := hx_pair i b hiJ hb hbi.symm
        dsimp [s] at hs_one
        linarith [hx_nonneg i, hx_nonneg b, hpair]
      exact supported_mem_convexHull_binarySlice J hx_nonneg hx_outside
        (by dsimp [s] at hs_one; simpa [s] using hs_one)
    · -- Split `x` into the normalized zero-on-`J` remainder plus a `J`-supported simplex point.
      have hs_lt : s < 1 := by
        exact lt_of_le_of_ne hs_le hs_one
      have hs_pos : 0 < s := by
        exact lt_of_le_of_ne hs_nonneg (Ne.symm hs_zero)
      let y : Fin n → ℝ := fun i ↦ if i ∈ J then 0 else x i / (1 - s)
      let u : Fin n → ℝ := fun i ↦ if i ∈ J then x i / s else 0
      have hy_mem :
          y ∈ binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J := by
        dsimp [y, s]
        exact normalizedRemainder_mem_binarySlice hx hJroom hs_lt
      have hu_mem :
          u ∈ convexHull ℝ
            (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) := by
        apply supported_mem_convexHull_binarySlice J
        · intro i
          by_cases hiJ : i ∈ J
          · simp [u, hiJ, div_nonneg (hx_nonneg i) hs_pos.le]
          · simp [u, hiJ]
        · intro i hiJ
          simp [u, hiJ]
        · calc
            J.sum u = J.sum (fun j ↦ x j / s) := by
                        refine Finset.sum_congr rfl ?_
                        intro j hj
                        simp [u, hj]
            _ = J.sum x / s := by
                  rw [Finset.sum_div]
            _ = 1 := by
                  dsimp [s]
                  simpa [hs_pos.ne']
      have hy_hull :
          y ∈ convexHull ℝ
            (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) :=
        subset_convexHull ℝ _ hy_mem
      have hx_combo :
          (1 - s) • y + s • u = x := by
        ext i
        by_cases hiJ : i ∈ J
        · simp [y, u, hiJ]
          field_simp [hs_pos.ne']
        · have hden : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_one)
          simp [y, u, hiJ]
          field_simp [hden]
      have hcombo_mem :
          (1 - s) • y + s • u ∈ convexHull ℝ
            (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) := by
        exact (convex_convexHull ℝ _) hy_hull hu_mem (by linarith) hs_pos.le (by linarith)
      simpa [hx_combo] using hcombo_mem

/-- Removing two distinct elements from a set of size `k + 2` leaves a subset of size `k`.
The original sum splits into the remaining sum and the two removed terms. -/
private lemma erase_two_card_subset_sum
    {k : ℕ}
    {L : Finset (Fin n)}
    {a b : Fin n}
    (ha : a ∈ L)
    (hb : b ∈ L)
    (hab : a ≠ b)
    (hL : L.card = k + 2) :
    (((L.erase a).erase b).card = k) ∧
      (((L.erase a).erase b) ⊆ L) ∧
  ∀ x : Fin n → ℝ, L.sum x = ((L.erase a).erase b).sum x + x a + x b := by
  have hb_erase : b ∈ L.erase a := by
    exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard_a : (L.erase a).card + 1 = L.card := by
    simpa [ha] using Finset.card_erase_add_one ha
  have hcard_b : ((L.erase a).erase b).card + 1 = (L.erase a).card := by
    simpa [hb_erase] using Finset.card_erase_add_one hb_erase
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro i hi
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  · intro x
    calc
      L.sum x = (L.erase a).sum x + x a := by
            simpa using (Finset.sum_erase_add (s := L) (f := x) ha).symm
      _ = ((L.erase a).erase b).sum x + x b + x a := by
            simpa using (Finset.sum_erase_add (s := L.erase a) (f := x) hb_erase).symm
      _ = ((L.erase a).erase b).sum x + x a + x b := by
            ring

/-- If at least two indices lie outside `J`, the convex hull of the pairwise packing
points binary on `J` is exactly the outside-pair relaxation. -/
lemma convexHull_binarySlice_eq_pairRelaxation
    (J : Finset (Fin n))
    (hJroom : J.card + 2 ≤ n) :
    convexHull ℝ
        (binary_prefix_points_on_subset (Nat.le_refl n) (PairwisePacking.polyhedron n) J) =
      pairRelaxation n J := by
  -- Bound the binary generators, then decompose every relaxation point.
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_pairRelaxation (n := n) J)
    intro x hx
    rw [mem_binary_prefix_points_on_subset_iff] at hx
    simp only [Fin.castLE_rfl, id_eq] at hx
    have hx_nonneg := (mem_polyhedron_iff.mp hx.1).1
    rw [mem_pairRelaxation_iff]
    refine ⟨hx_nonneg, ?_⟩
    intro a b ha hb hab
    by_cases hOne : ∃ j : Fin n, j ∈ J ∧ x j = 1
    · rcases hOne with ⟨j, hjJ, hj_one⟩
      have hxa_zero : x a = 0 := by
        have hpair := pairwise_bound_of_ne hx.1 (show j ≠ a by
          intro hEq
          exact ha (hEq ▸ hjJ))
        linarith [hx_nonneg a, hpair, hj_one]
      have hxb_zero : x b = 0 := by
        have hpair := pairwise_bound_of_ne hx.1 (show j ≠ b by
          intro hEq
          exact hb (hEq ▸ hjJ))
        linarith [hx_nonneg b, hpair, hj_one]
      have hJ_sum : J.sum x = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [hj_one]
        · intro i hiJ hij
          have hxi_zero : x i = 0 := by
            have hpair := pairwise_bound_of_ne hx.1 (show j ≠ i by
              exact hij.symm)
            linarith [hx_nonneg i, hpair, hj_one]
          simp [hxi_zero]
        · intro hj_not_mem
          exact (hj_not_mem hjJ).elim
      linarith [hJ_sum, hxa_zero, hxb_zero]
    · have hJ_sum : J.sum x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hiJ
        rcases hx.2 i hiJ with hxi_zero | hxi_one
        · exact hxi_zero
        · exfalso
          exact hOne ⟨i, hiJ, hxi_one⟩
      have hpair := pairwise_bound_of_ne hx.1 hab
      linarith [hpair, hJ_sum]
  · intro x hx
    exact mem_convexHull_binarySlice_of_mem_pairRelaxation hx hJroom

/-- Intersecting the fixed-slice pair relaxations over all `k`-subsets
recovers the `(k + 2)`-subset-sum relaxation when `k + 2 ≤ n`. -/
lemma iInter_pairRelaxation_eq_subsetSumRelaxation
    (n k : ℕ)
    (hk : k + 2 ≤ n) :
    (⋂ J : {J : Finset (Fin n) // J.card = k},
      pairRelaxation n J.1) =
      subsetSumRelaxation n k := by
  ext x
  constructor
  · intro hx
    simp only [Set.mem_iInter] at hx
    rw [mem_subsetSumRelaxation_iff]
    have hk_le : k ≤ n := by
      omega
    have hk_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using hk_le
    obtain ⟨J0, -, hJ0card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) hk_univ
    refine ⟨(mem_pairRelaxation_iff.mp (hx ⟨J0, hJ0card⟩)).1, ?_⟩
    intro L hL
    have hL_two : 1 < L.card := by
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hL_two
    rcases erase_two_card_subset_sum
      (L := L) (a := a) (b := b) (k := k) (ha := ha) (hb := hb) (hab := hab) (hL := hL) with
      ⟨hcard, -, hsum⟩
    let J : Finset (Fin n) := (L.erase a).erase b
    have hpair :
        J.sum x + x a + x b ≤ 1 := by
      have hxJ := mem_pairRelaxation_iff.mp (hx ⟨J, hcard⟩)
      exact hxJ.2 a b (by simp [J]) (by simp [J]) hab
    have hsumL : L.sum x = J.sum x + x a + x b := by
      simpa [J] using hsum x
    rw [hsumL]
    exact hpair
  · intro hx
    rw [mem_subsetSumRelaxation_iff] at hx
    simp only [Set.mem_iInter]
    intro J
    rcases J with ⟨J, hJcard⟩
    rw [mem_pairRelaxation_iff]
    refine ⟨hx.1, ?_⟩
    intro a b ha hb hab
    have hcard_insert : (insert a (insert b J)).card = k + 2 := by
      simp [ha, hb, hab, hJcard]
    have hineq : (insert a (insert b J)).sum x ≤ 1 := hx.2 (insert a (insert b J)) hcard_insert
    have hsum_insert : (insert a (insert b J)).sum x = J.sum x + x a + x b := by
      rw [Finset.sum_insert (by simp [ha, hab]), Finset.sum_insert hb]
      ring
    rw [hsum_insert] at hineq
    exact hineq

/-- One full-coordinate lift-and-project step raises the cardinality in the subset-sum
constraints from `k + 2` to `k + 3` when `k + 3 ≤ n`. -/
lemma prefixClosure_subsetSumRelaxation (k : ℕ) (hk : k + 3 ≤ n) :
    prefix_lift_project_closure (Nat.le_refl n) (subsetSumRelaxation n k) =
      subsetSumRelaxation n (k + 1) := by
  classical
  have sum_le_of_card_le {m : ℕ} {z : Fin n → ℝ}
      (hz : z ∈ subsetSumRelaxation n m) (hm : m + 2 ≤ n)
      (J : Finset (Fin n)) (hJ : J.card ≤ m + 2) : J.sum z ≤ 1 := by
    rw [mem_subsetSumRelaxation_iff] at hz
    obtain ⟨K, hJK, hK⟩ := Finset.exists_superset_card_eq hJ (by simpa using hm)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hJK (fun j _ _ ↦ hz.1 j)).trans (hz.2 K hK)
  have eq_single_of_eq_one {m : ℕ} {z : Fin n → ℝ} {i : Fin n}
      (hz : z ∈ subsetSumRelaxation n m) (hm : m + 2 ≤ n)
      (hi : z i = 1) : z = Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst j
      simpa using hi
    · have hpair := sum_le_of_card_le hz hm ({j, i} : Finset (Fin n))
        (by simp [hji])
      have hsum : z j + z i ≤ 1 := by simpa [hji] using hpair
      rw [Pi.single_eq_of_ne hji]
      linarith [(mem_subsetSumRelaxation_iff.mp hz).1 j]
  have single_nonneg (i j : Fin n) : 0 ≤ (Pi.single i 1 : Fin n → ℝ) j := by
    by_cases hji : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hji]
  have single_sum_le (i : Fin n) (J : Finset (Fin n)) :
      J.sum (Pi.single i (1 : ℝ)) ≤ 1 := by
    simpa using (Finset.sum_le_univ_sum_of_nonneg (s := J) (single_nonneg i))
  ext x
  rw [mem_prefix_lift_project_closure_iff]
  simp only [Fin.castLE_rfl, id_eq, coordinate_lift_project_hull_def]
  constructor
  · intro hx
    apply mem_subsetSumRelaxation_iff.mpr
    refine ⟨?_, ?_⟩
    · intro i
      have hconv : Convex ℝ {z : Fin n → ℝ | 0 ≤ z i} := by
        intro u hu v hv a b ha hb _
        change 0 ≤ u i at hu
        change 0 ≤ v i at hv
        change 0 ≤ a * u i + b * v i
        exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
      refine convexHull_min ?_ hconv (hx i)
      intro z hz
      rcases hz with h | h <;> exact (mem_subsetSumRelaxation_iff.mp h.1).1 i
    · intro L hL
      -- Split at a coordinate of `L` so the zero section reduces to a smaller support.
      obtain ⟨i, hi⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
      have hconv : Convex ℝ {z : Fin n → ℝ | L.sum z ≤ 1} := by
        intro u hu v hv a b ha hb hab
        change L.sum u ≤ 1 at hu
        change L.sum v ≤ 1 at hv
        change L.sum (a • u + b • v) ≤ 1
        have hsum : L.sum (a • u + b • v) = a * L.sum u + b * L.sum v := by
          simp [Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
        rw [hsum]
        calc
          _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
          _ = 1 := by simpa using hab
      refine convexHull_min ?_ hconv (hx i)
      intro z hz
      rcases hz with ⟨hz, hzi⟩ | ⟨hz, hzi⟩
      · change z i = 0 at hzi
        have hcard : (L.erase i).card = k + 2 := by
          rw [Finset.card_erase_of_mem hi]
          omega
        change L.sum z ≤ 1
        rw [← Finset.sum_erase_add L z hi, hzi, add_zero]
        exact (mem_subsetSumRelaxation_iff.mp hz).2 _ hcard
      · change z i = 1 at hzi
        rw [eq_single_of_eq_one hz (by omega) hzi]
        exact single_sum_le i L
  · intro hx i
    have hi_le : x i ≤ 1 := by
      simpa using sum_le_of_card_le hx hk ({i} : Finset (Fin n)) (by simp)
    have ⟨hx_nonneg, hx_sum⟩ := mem_subsetSumRelaxation_iff.mp hx
    have hi_nonneg := hx_nonneg i
    have hsingle : Pi.single i (1 : ℝ) ∈
        (subsetSumRelaxation n k ∩ {z : Fin n → ℝ | z i = 1}) := by
      exact ⟨mem_subsetSumRelaxation_iff.mpr ⟨single_nonneg i, fun J _ ↦ single_sum_le i J⟩,
        by simp⟩
    have hsingle_hull := subset_convexHull ℝ _
      (Set.mem_union_right
        (subsetSumRelaxation n k ∩ {z : Fin n → ℝ | z i = 0}) hsingle)
    rcases hi_le.eq_or_lt with hi | hi
    · rw [eq_single_of_eq_one hx hk hi]
      exact hsingle_hull
    · let y : Fin n → ℝ := fun j ↦ if j = i then 0 else x j / (1 - x i)
      have hden : 0 < 1 - x i := sub_pos.mpr hi
      have hyi : y i = 0 := by simp [y]
      have hy_nonneg (j : Fin n) : 0 ≤ y j := by
        by_cases hji : j = i
        · simp [y, hji]
        · simp [y, hji, div_nonneg (hx_nonneg j) hden.le]
      have hy : y ∈ subsetSumRelaxation n k := by
        refine mem_subsetSumRelaxation_iff.mpr ⟨hy_nonneg, ?_⟩
        intro J hJ
        -- Enlarge the support off `i`, leaving room to insert `i` before using the bound on `x`.
        have hroom : k + 2 ≤ (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨K, hJK, hK, hcard⟩ := Finset.exists_subsuperset_card_eq
          (Finset.erase_subset_erase i (Finset.subset_univ J))
          ((Finset.card_erase_le : (J.erase i).card ≤ J.card).trans hJ.le) hroom
        have hiK : i ∉ K := fun h ↦ Finset.notMem_erase i _ (hK h)
        have hbound := hx_sum (insert i K) (by rw [Finset.card_insert_of_notMem hiK, hcard])
        rw [Finset.sum_insert hiK] at hbound
        have hyK : K.sum y ≤ 1 := by
          have hsum : K.sum y = K.sum x / (1 - x i) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := fun h ↦ hiK (h ▸ hj)
            simp [y, hji]
          rw [hsum, div_le_iff₀ hden, one_mul]
          linarith
        have hsum : (J.erase i).sum y = J.sum y := by
          apply Finset.sum_subset (Finset.erase_subset i J)
          intro j hj hj'
          have hji : j = i := by
            by_contra hne
            exact hj' (Finset.mem_erase.mpr ⟨hne, hj⟩)
          exact hji.symm ▸ hyi
        rw [← hsum]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hJK (fun j _ _ ↦ hy_nonneg j)).trans hyK
      have hy_hull := subset_convexHull ℝ _
        (Set.mem_union_left
          (subsetSumRelaxation n k ∩ {z : Fin n → ℝ | z i = 1})
          (show y ∈ subsetSumRelaxation n k ∩ {z : Fin n → ℝ | z i = 0}
            from ⟨hy, hyi⟩))
      have hrepr : (1 - x i) • y + x i • Pi.single i (1 : ℝ) = x := by
        funext j
        change (1 - x i) * y j + x i * (Pi.single i 1 : Fin n → ℝ) j = x j
        by_cases hji : j = i
        · subst j
          simp [hyi]
        · simp [y, hji, mul_div_cancel₀ _ hden.ne']
      rw [← hrepr]
      exact (convex_convexHull ℝ _) hy_hull hsingle_hull hden.le hi_nonneg (by ring)

/-- For `k + 2 ≤ n`, the `k`th lift-and-project closure of
`P = {x ∈ ℝ_+^n | x_i + x_j ≤ 1 for all 1 ≤ i < j ≤ n}` is exactly the set
`{x ∈ ℝ_+^n | ∑_{j ∈ J} x_j ≤ 1 for all J with |J| = k + 2}`. -/
theorem kth_lift_project_closure_eq_subsetSumRelaxation
    (n k : ℕ)
    (hk : k + 2 ≤ n) :
    kth_lift_project_closure (Nat.le_refl n) (PairwisePacking.polyhedron n) k =
      subsetSumRelaxation n k := by
  induction k with
  | zero =>
      rw [kth_lift_project_closure_zero]
      ext x
      rw [PairwisePacking.mem_polyhedron_iff, mem_subsetSumRelaxation_iff]
      constructor
      · rintro ⟨hx, hpair⟩
        refine ⟨hx, ?_⟩
        intro J hJ
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hJ
        rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
        rcases lt_or_gt_of_ne hij with h | h
        · exact hpair h
        · simpa [add_comm] using hpair h
      · rintro ⟨hx, hsum⟩
        refine ⟨hx, ?_⟩
        intro i j hij
        simpa [hij.ne] using hsum ({i, j} : Finset (Fin n)) (by simp [hij.ne])
  | succ k ih =>
      rw [kth_lift_project_closure_succ, ih (by omega)]
      exact prefixClosure_subsetSumRelaxation k (by omega)

/-- Membership in the `k`th lift-and-project closure of the pairwise packing polyhedron is exactly
nonnegativity together with the subset-sum inequalities `∑_{j ∈ J} x_j ≤ 1` for all
`(k + 2)`-element sets `J`. -/
theorem mem_kth_lift_project_closure_iff
    {k : ℕ}
    (hk : k + 2 ≤ n)
    {x : Fin n → ℝ} :
    x ∈ kth_lift_project_closure (Nat.le_refl n) (PairwisePacking.polyhedron n) k ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ J : Finset (Fin n), J.card = k + 2 → J.sum x ≤ 1 := by
  rw [kth_lift_project_closure_eq_subsetSumRelaxation n k hk]
  exact mem_subsetSumRelaxation_iff

end PairwisePacking
