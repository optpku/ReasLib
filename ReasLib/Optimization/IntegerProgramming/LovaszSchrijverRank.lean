/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Logic.Function.Iterate
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semidefinite Lovász–Schrijver rank of the vertex-cut cube

The vertex-cut region cuts off every binary vertex of the unit cube,
so its binary hull is empty. A point with all coordinates in
`{0, 1/2, 1}` survives any number of semidefinite Lovász–Schrijver
rounds strictly smaller than its number of half coordinates. The
proof uses a Bernoulli moment matrix to certify each round. In
dimension `n ≥ 2`, the cube center therefore survives `n - 1` rounds.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.6.
-/

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

variable {n : ℕ}

/-- The region in the full real coordinate space defined by the inequalities
`1 / 2 ≤ ∑ j ∈ J, x j + ∑ j ∉ J, (1 - x j)` for every subset `J` of the coordinates. The
second sum runs over the complement of `J`. -/
def vertexCutRegion
    (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ J : Finset (Fin n),
      (1 / 2 : ℝ) ≤
        Finset.sum J (fun j ↦ x j) +
          Finset.sum (Finset.univ \ J) (fun j ↦ (1 - x j))}

/-- Membership in `vertexCutRegion n` means satisfying the subset inequality for every
`J : Finset (Fin n)`. -/
theorem mem_vertexCutRegion_iff
    (n : ℕ)
    (x : Fin n → ℝ) :
    x ∈ vertexCutRegion n ↔
      ∀ J : Finset (Fin n),
        (1 / 2 : ℝ) ≤
          Finset.sum J (fun j ↦ x j) +
            Finset.sum (Finset.univ \ J) (fun j ↦ (1 - x j)) :=
  Iff.rfl

/-- The point `(1 / 2, …, 1 / 2)` in `ℝ^n`. -/
noncomputable def cubeCenter
    (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / 2

/-- Every coordinate of `cubeCenter n` is `1 / 2`. -/
theorem cubeCenter_apply
    (n : ℕ)
    (i : Fin n) :
    cubeCenter n i = 1 / 2 :=
  rfl

/-- A point with coordinates in `{0, 1/2, 1}` and at least one half coordinate belongs
to the vertex-cut region. -/
private lemma mem_vertexCutRegion_of_halfIntegral
    (x : Fin n → ℝ)
    (hxValues : ∀ i, x i = 1 / 2 ∨ x i = 0 ∨ x i = 1)
    (hxHalf : ∃ i, x i = 1 / 2) :
    x ∈ vertexCutRegion n := by
  -- Every ternary coordinate lies in the unit interval.
  have hxNonneg : ∀ i, 0 ≤ x i := by
    intro i
    rcases hxValues i with hi | hi | hi
    · rw [hi]
      norm_num
    · rw [hi]
    · rw [hi]
      norm_num
  have hxLeOne : ∀ i, x i ≤ 1 := by
    intro i
    rcases hxValues i with hi | hi | hi
    · rw [hi]
      norm_num
    · rw [hi]
      norm_num
    · rw [hi]
  obtain ⟨i, hiHalf⟩ := hxHalf
  rw [mem_vertexCutRegion_iff]
  intro J
  have hleftNonneg : 0 ≤ Finset.sum J (fun j ↦ x j) :=
    Finset.sum_nonneg fun j _ ↦ hxNonneg j
  have hrightNonneg :
      0 ≤ Finset.sum (Finset.univ \ J) (fun j ↦ 1 - x j) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hxLeOne j)
  by_cases hiJ : i ∈ J
  · -- If the half coordinate lies in `J`, it alone supplies the required lower bound.
    have hiLeLeft : x i ≤ Finset.sum J (fun j ↦ x j) :=
      Finset.single_le_sum (fun j _ ↦ hxNonneg j) hiJ
    linarith
  · -- Otherwise its complementary summand supplies the same lower bound.
    have hiCompl : i ∈ Finset.univ \ J := by
      simp [hiJ]
    have hiLeRight :
        1 - x i ≤ Finset.sum (Finset.univ \ J) (fun j ↦ 1 - x j) :=
      Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hxLeOne j)) hiCompl
    linarith

/-- Updating coordinate `i` to a value other than `1/2` erases `i` from the set
of half coordinates. -/
private lemma halfCoordinateFilter_update_of_ne
    (x : Fin n → ℝ)
    (i : Fin n)
    (b : ℝ)
    (hb : b ≠ 1 / 2) :
    Finset.univ.filter (fun j ↦ Function.update x i b j = 1 / 2) =
      (Finset.univ.filter (fun j ↦ x j = 1 / 2)).erase i := by
  -- Compare membership pointwise, separating the updated coordinate from all others.
  ext j
  by_cases hji : j = i
  · subst j
    have hb' : b ≠ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using hb
    simp [hb']
  · simp [hji]

/-- A point with coordinates in `{0, 1/2, 1}` belongs to the `k`th semidefinite
Lovász–Schrijver iterate of the vertex-cut region when `k` is strictly less than its
number of half coordinates. -/
theorem halfIntegral_mem_iterate_vertexCutRegion
    (k : ℕ)
    (x : Fin n → ℝ)
    (hxValues : ∀ i, x i = 1 / 2 ∨ x i = 0 ∨ x i = 1)
    (hk : k < (Finset.univ.filter (fun i ↦ x i = 1 / 2)).card) :
    x ∈ (lovasz_schrijver_N_plus^[k]) (vertexCutRegion n) := by
  induction k generalizing x with
  | zero =>
      -- A positive half-coordinate count gives the half coordinate needed by the base polytope.
      simp only [Function.iterate_zero_apply]
      have hcardPos : 0 < (Finset.univ.filter (fun i ↦ x i = 1 / 2)).card := hk
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcardPos
      have hiHalf : x i = 1 / 2 := (Finset.mem_filter.mp hi).2
      have hxHalf : ∃ i, x i = 1 / 2 := Exists.intro i hiHalf
      exact mem_vertexCutRegion_of_halfIntegral x hxValues hxHalf
  | succ k ih =>
      let Q : Set (Fin n → ℝ) :=
        (lovasz_schrijver_N_plus^[k]) (vertexCutRegion n)
      have hxBounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
        intro i
        rcases hxValues i with hi | hi | hi
        · constructor
          · rw [hi]
            norm_num
          · rw [hi]
            norm_num
        · constructor
          · rw [hi]
          · rw [hi]
            norm_num
        · constructor
          · rw [hi]
            norm_num
          · rw [hi]
      have hupdateValues :
          ∀ i b, b = 0 ∨ b = 1 →
            ∀ j, Function.update x i b j = 1 / 2 ∨
              Function.update x i b j = 0 ∨ Function.update x i b j = 1 := by
        intro i b hb j
        by_cases hji : j = i
        · subst j
          rcases hb with rfl | rfl
          · simp
          · simp
        · simpa [hji] using hxValues j
      have hupdateCard :
          ∀ i b, b ≠ 1 / 2 →
            k < (Finset.univ.filter
              (fun j ↦ Function.update x i b j = 1 / 2)).card := by
        intro i b hb
        rw [halfCoordinateFilter_update_of_ne x i b hb]
        by_cases hiHalf : i ∈ Finset.univ.filter (fun j ↦ x j = 1 / 2)
        · rw [Finset.card_erase_of_mem hiHalf]
          omega
        · rw [Finset.erase_eq_of_notMem hiHalf]
          omega
      have hzeroNeHalf : (0 : ℝ) ≠ 1 / 2 := by
        norm_num
      have honeNeHalf : (1 : ℝ) ≠ 1 / 2 := by
        norm_num
      have hzeroMem : ∀ i, Function.update x i 0 ∈ Q := by
        intro i
        apply ih (Function.update x i 0)
        · exact hupdateValues i 0 (Or.inl rfl)
        · exact hupdateCard i 0 hzeroNeHalf
      have honeMem : ∀ i, Function.update x i 1 ∈ Q := by
        intro i
        apply ih (Function.update x i 1)
        · exact hupdateValues i 1 (Or.inr rfl)
        · exact hupdateCard i 1 honeNeHalf
      have hcardPos : 0 < (Finset.univ.filter (fun i ↦ x i = 1 / 2)).card := by
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcardPos
      have hiHalf : x i = 1 / 2 := (Finset.mem_filter.mp hi).2
      have hzeroHull : ∀ j, Function.update x j 0 ∈ convexHull ℝ Q := by
        intro j
        exact subset_convexHull ℝ Q (hzeroMem j)
      have honeHull : ∀ j, Function.update x j 1 ∈ convexHull ℝ Q := by
        intro j
        exact subset_convexHull ℝ Q (honeMem j)
      have hcoeffNonneg : (0 : ℝ) ≤ 1 / 2 := by
        norm_num
      have hcoeffSum : (1 / 2 : ℝ) + 1 / 2 = 1 := by
        norm_num
      have hxMidpoint :
          (1 / 2 : ℝ) • Function.update x i 0 +
              (1 / 2 : ℝ) • Function.update x i 1 = x := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [hiHalf]
        · simp [hji]
          ring
      have hxHull : x ∈ convexHull ℝ Q := by
        have hmidpointMem :=
          (convex_convexHull ℝ Q) (hzeroHull i) (honeHull i)
            hcoeffNonneg hcoeffNonneg hcoeffSum
        rwa [hxMidpoint] at hmidpointMem
      -- The Bernoulli witness turns the predecessor updates into one `N₊` step.
      rw [Function.iterate_succ_apply']
      rw [mem_lovasz_schrijver_N_plus_iff]
      exact Exists.intro (bernoulliMomentMatrix x)
        (bernoulliMomentMatrix_spec Q x hxBounds hxHull hzeroHull honeHull)

/-- The vertex-cut region has no binary points. -/
private lemma zeroOnePoints_vertexCutRegion_eq_empty
    (n : ℕ) :
    zero_one_points (Nat.le_refl n) (vertexCutRegion n) = ∅ := by
  -- A binary point violates the inequality indexed by precisely its zero coordinates.
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_zero_one_points_iff] at hx
  rcases hx with ⟨hxPolytope, hxBinaryRaw⟩
  have hxBinary : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    simpa using hxBinaryRaw
  let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 0)
  have hineq := (mem_vertexCutRegion_iff n x).1 hxPolytope J
  have hleft : Finset.sum J (fun j ↦ x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hright : Finset.sum (Finset.univ \ J) (fun j ↦ 1 - x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjNot : j ∉ J := (Finset.mem_sdiff.mp hj).2
    rcases hxBinary j with hjZero | hjOne
    · exfalso
      apply hjNot
      simp [J, hjZero]
    · simp [hjOne]
  rw [hleft, hright] at hineq
  norm_num at hineq

/-- For `n ≥ 2`, the center of the unit cube lies in the `(n - 1)`st semidefinite
Lovász–Schrijver iterate of the vertex-cut region. -/
theorem cubeCenter_mem_iterate_vertexCutRegion
    (n : ℕ)
    (hn : 2 ≤ n) :
    cubeCenter n ∈
      (lovasz_schrijver_N_plus^[n - 1]) (vertexCutRegion n) := by
  -- All `n` coordinates are half-integral, so the rank invariant reaches step `n - 1`.
  apply halfIntegral_mem_iterate_vertexCutRegion
  · intro i
    exact Or.inl (cubeCenter_apply n i)
  · simp [cubeCenter_apply]
    omega

/-- For `n ≥ 2` and `k < n`, the `k`th semidefinite Lovász–Schrijver iterate of the
vertex-cut region differs from the convex hull of its binary points. -/
theorem iterate_vertexCutRegion_ne_zeroOneConvexHull
    (n k : ℕ)
    (hn : 2 ≤ n)
    (hk : k < n) :
    (lovasz_schrijver_N_plus^[k]) (vertexCutRegion n) ≠
      convexHull ℝ (zero_one_points (Nat.le_refl n) (vertexCutRegion n)) := by
  -- The half point remains on the left, whereas the binary set and its hull are empty.
  intro heq
  have hhalf :
      cubeCenter n ∈
        (lovasz_schrijver_N_plus^[k]) (vertexCutRegion n) := by
    by_cases hkLast : k = n - 1
    · rw [hkLast]
      exact cubeCenter_mem_iterate_vertexCutRegion n hn
    · apply halfIntegral_mem_iterate_vertexCutRegion
      · intro i
        exact Or.inl (cubeCenter_apply n i)
      · simp [cubeCenter_apply]
        omega
  rw [heq, zeroOnePoints_vertexCutRegion_eq_empty, convexHull_empty] at hhalf
  exact hhalf

end ReasLib.Optimization.IntegerProgramming
