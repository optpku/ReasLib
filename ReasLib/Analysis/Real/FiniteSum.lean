/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Project credit: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequalities for finite real sums

Finite Cauchy–Schwarz bounds the absolute value of a sum of products by
the product of the two Euclidean lengths. Expanding the sum of squares
of a pointwise sum gives the Euclidean triangle inequality. A separate
estimate bounds the square of a sum of two weighted terms and two errors.

The module also shows how to reach a smaller prescribed sum by lowering
one component or by lowering every component of a nonempty finite family.
A strict gap at one component gives a strict inequality of sums when
it exceeds the total slack at the other components.

A nonempty finite maximum is attained. Its absolute value and the exponential
of any real multiple are bounded by finite sums.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 1.1.
-/

@[expose] public section

namespace Real

/-- Square root is subadditive on the nonnegative reals. -/
theorem sqrt_add_le_add_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  refine sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
  rw [add_sq, sq_sqrt hx, sq_sqrt hy]
  linarith only [mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

/-- Subadditivity on finite sums, with nonnegativity needed only on the
summation set. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sqrt_add_le_add_sqrt _ _ (hf i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg hs)).trans (add_le_add le_rfl (ih hs))

/-- The scalar product of two finite real families is bounded below by the negative product of their Euclidean lengths. -/
lemma neg_sqrt_mul_sqrt_le_sum_mul {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    -(Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ≤
      s.sum (fun i : ι => a i * b i) := by
  apply neg_le.mp
  simpa only [neg_mul, neg_sq, Finset.sum_neg_distrib] using
    Real.sum_mul_le_sqrt_mul_sqrt s (fun i => -a i) b

/-- The absolute scalar product of two finite real families is bounded by the product of their Euclidean lengths. -/
lemma abs_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |s.sum (fun i : ι => a i * b i)| ≤
      Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
  exact abs_le.mpr ⟨neg_sqrt_mul_sqrt_le_sum_mul s a b, Real.sum_mul_le_sqrt_mul_sqrt s a b⟩

/-- Weighted Cauchy–Schwarz. The weight on the pairing may interpolate
two different weights on the squared norms. -/
theorem abs_sum_weighted_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {w p q : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hw : ∀ i ∈ s, w i = √(p i) * √(q i)) :
    |∑ i ∈ s, w i * (a i * b i)| ≤
      √(∑ i ∈ s, p i * a i ^ 2) * √(∑ i ∈ s, q i * b i ^ 2) := by
  have h := abs_sum_mul_le_sqrt_mul_sqrt s (fun i => √(p i) * a i) (fun i => √(q i) * b i)
  have sq (u f : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
      ∑ i ∈ s, (√(u i) * f i) ^ 2 = ∑ i ∈ s, u i * f i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hu i hi)]
  rw [sq p a hp, sq q b hq] at h
  refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) h
  exact fun i hi => by rw [hw i hi, mul_mul_mul_comm]

/-- The sum of the squares of coordinate sums expands into the two sums of squares and twice the scalar product. -/
lemma sum_add_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ)) =
      s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
        s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
        2 * s.sum (fun i : ι => a i * b i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The sum of squared coordinate sums is bounded by the square of the sum of the Euclidean lengths. -/
lemma sum_add_sq_le_rhs_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ)) ≤
      (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
  rw [sum_add_sq, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt s a b]

/-- The Euclidean length of a sum of finite real families is at most the sum of their Euclidean lengths. -/
theorem sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
  apply (Real.sqrt_le_iff).2
  refine And.intro ?_ ?_
  · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact sum_add_sq_le_rhs_sq s a b

/-- The square of a sum of two weighted terms and two error terms is bounded by
four times the sum of their squares, with the two weighted squares bounded using the
larger squared weight. -/
theorem sq_weighted_four_sum_le
    (A B x y e₀ e₁ : ℝ) :
    (A * x + B * y + e₀ + e₁) ^ 2 ≤
      4 * (max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2)) := by
  -- Group the weighted terms and error terms, then apply the two-term square bound twice.
  let a := A * x
  let b := B * y
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have he : (e₀ + e₁) ^ 2 ≤ 2 * (e₀ ^ 2 + e₁ ^ 2) := by
    nlinarith [sq_nonneg (e₀ - e₁)]
  have hfour :
      (a + b + e₀ + e₁) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by
    calc
      (a + b + e₀ + e₁) ^ 2 = ((a + b) + (e₀ + e₁)) ^ 2 := by ring
      _ ≤ 2 * ((a + b) ^ 2 + (e₀ + e₁) ^ 2) := by
        nlinarith [sq_nonneg ((a + b) - (e₀ + e₁))]
      _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * (e₀ ^ 2 + e₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hab he) (by norm_num)
      _ = 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by ring
  -- Dominate each weighted square by the shared maximum coefficient.
  have ha : a ^ 2 ≤ max (A ^ 2) (B ^ 2) * x ^ 2 := by
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hb : b ^ 2 ≤ max (A ^ 2) (B ^ 2) * y ^ 2 := by
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hsquares :
      a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
        max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2) := by
    calc
      a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
          (max (A ^ 2) (B ^ 2) * x ^ 2 +
            max (A ^ 2) (B ^ 2) * y ^ 2) + e₀ ^ 2 + e₁ ^ 2 :=
        add_le_add (add_le_add (add_le_add ha hb) (le_refl _)) (le_refl _)
      _ = max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) +
          (e₀ ^ 2 + e₁ ^ 2) := by ring
  calc
    (A * x + B * y + e₀ + e₁) ^ 2 = (a + b + e₀ + e₁) ^ 2 := by
      simp only [a, b]
    _ ≤ 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := hfour
    _ ≤ 4 *
        (max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hsquares (by norm_num)

/-- Split a strict inequality for a real sum by lowering one component. -/
lemma exists_sum_eq_lower_one {m : Nat} (hm : 0 < m) {r : Fin m → Real} {α : Real} :
    (Finset.univ.sum (fun i => r i) > α) →
      ∃ i0 : Fin m,
        ∃ a : Fin m → Real,
          a i0 < r i0 ∧
          (∀ i ≠ i0, a i = r i) ∧
          (Finset.univ.sum (fun i => a i) = α) := by
  classical
  intro hgt
  let i0 : Fin m := ⟨0, hm⟩
  let a : Fin m → Real :=
    fun i => if h : i = i0 then α - (Finset.univ.erase i0).sum (fun j => r j) else r i
  refine ⟨i0, a, ?_, ?_, ?_⟩
  · have hsum :
        Finset.univ.sum (fun i => r i) =
          r i0 + (Finset.univ.erase i0).sum (fun j => r j) := by
      symm
      exact
        (Finset.add_sum_erase (s := Finset.univ) (f := fun i => r i) (a := i0) (by simp))
    have hlt : α - (Finset.univ.erase i0).sum (fun j => r j) < r i0 := by
      have : α < r i0 + (Finset.univ.erase i0).sum (fun j => r j) := by
        linarith [hsum, hgt]
      linarith
    simpa [a] using hlt
  · intro i hi
    have hne : i ≠ i0 := by
      exact hi
    simp [a, hne]
  · have hsum_a :
        Finset.univ.sum (fun i => a i) =
          a i0 + (Finset.univ.erase i0).sum (fun i => a i) := by
      symm
      exact
        (Finset.add_sum_erase (s := Finset.univ) (f := fun i => a i) (a := i0) (by simp))
    have hsum_erase :
        (Finset.univ.erase i0).sum (fun i => a i) =
          (Finset.univ.erase i0).sum (fun i => r i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [a, hne]
    calc
      Finset.univ.sum (fun i => a i) =
          a i0 + (Finset.univ.erase i0).sum (fun i => a i) := hsum_a
      _ = a i0 + (Finset.univ.erase i0).sum (fun i => r i) := by
        simp [hsum_erase]
      _ = (α - (Finset.univ.erase i0).sum (fun j => r j)) +
            (Finset.univ.erase i0).sum (fun i => r i) := by
        simp [a]
      _ = α := by
        linarith

/-- Split a strict sum inequality into strictly lower components with the same total. -/
lemma exists_sum_eq_of_lt_sum {m : Nat} (hm : 0 < m) {r : Fin m → Real} {α : Real}
    (hgt : Finset.univ.sum (fun i => r i) > α) :
    ∃ a : Fin m → Real, (∀ i, a i < r i) ∧ Finset.univ.sum (fun i => a i) = α := by
  classical
  set gap : Real := Finset.univ.sum (fun i => r i) - α
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith
  have hmpos : (0 : Real) < (m : Real) := by
    exact_mod_cast hm
  set ε : Real := gap / ((m : Real) + 1)
  have hεpos : 0 < ε := by
    have hdenom : 0 < (m : Real) + 1 := by linarith
    exact div_pos hgap hdenom
  let r' : Fin m → Real := fun i => r i - ε
  have hsum_r' :
      Finset.univ.sum (fun i => r' i) =
        Finset.univ.sum (fun i => r i) - (m : Real) * ε := by
    simp [r', sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const]
  have hmul_lt : (m : Real) * ε < gap := by
    have hdenom : 0 < (m : Real) + 1 := by linarith
    have hdiv_lt_one : (m : Real) / ((m : Real) + 1) < (1 : Real) := by
      have hm_lt : (m : Real) < (m : Real) + 1 := by linarith
      exact (div_lt_one hdenom).2 hm_lt
    have hmul :
        (m : Real) * ε = gap * ((m : Real) / ((m : Real) + 1)) := by
      dsimp [ε]
      calc
        (m : Real) * (gap / ((m : Real) + 1)) =
            (m : Real) * gap / ((m : Real) + 1) := by
              simp [mul_div_assoc]
        _ = gap * (m : Real) / ((m : Real) + 1) := by
              simp [mul_comm]
        _ = gap * ((m : Real) / ((m : Real) + 1)) := by
              simp [mul_div_assoc]
    have hmul_lt' : gap * ((m : Real) / ((m : Real) + 1)) < gap * 1 := by
      exact (mul_lt_mul_of_pos_left hdiv_lt_one hgap)
    simpa [hmul] using hmul_lt'
  have hsum_r'_gt : Finset.univ.sum (fun i => r' i) > α := by
    dsimp [gap] at hmul_lt
    linarith [hsum_r', hmul_lt]
  rcases exists_sum_eq_lower_one (m := m) (hm := hm) (r := r') (α := α) hsum_r'_gt with
    ⟨i0, a, ha_lt, ha_eq, ha_sum⟩
  refine ⟨a, ?_, ha_sum⟩
  intro i
  by_cases h : i = i0
  · have hlt : a i < r' i := by
      simpa [h] using ha_lt
    have hlt' : r' i < r i := by
      dsimp [r']
      linarith [hεpos]
    exact lt_of_lt_of_le hlt (le_of_lt hlt')
  · have hEq : a i = r' i := ha_eq i h
    have hlt : r' i < r i := by
      dsimp [r']
      linarith [hεpos]
    simpa [hEq] using hlt

/-- A strict gap at one component plus slack bounds on the others yields a strict sum. -/
lemma sum_lt_sum_of_slack_lt_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {β b ε : ι → Real} {i0 : ι}
    (_hgt : β i0 > b i0)
    (hslack : ∀ i ≠ i0, β i ≥ b i - ε i)
    (hε : (Finset.univ.erase i0).sum (fun i => ε i) < β i0 - b i0) :
    Finset.univ.sum (fun i => β i) > Finset.univ.sum (fun i => b i) := by
  have hrest : (Finset.univ.erase i0).sum (fun i => b i - ε i) ≤
      (Finset.univ.erase i0).sum β :=
    Finset.sum_le_sum fun i hi => hslack i (Finset.mem_erase.mp hi).1
  rw [Finset.sum_sub_distrib] at hrest
  rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i0),
    ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i0)]
  linarith

end Real

open scoped BigOperators

open Real in
/-- Exponentiating a real multiple of a nonempty finite maximum is bounded by the sum
of the exponentials at that same tilt. The maximum is attained, so the tilt can have either sign. -/
theorem exp_mul_sup'_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (t : ℝ) :
    exp (t * s.sup' hs f) ≤ ∑ i ∈ s, exp (t * f i) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hmax]
  apply Finset.single_le_sum _ hj
  intro i _
  exact (exp_pos _).le

/-- Bound `|sup' f| ≤ ∑ |fᵢ|` for finite sets. -/
theorem abs_sup'_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    |s.sup' hs f| ≤ ∑ i ∈ s, |f i| := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hmax]
  apply Finset.single_le_sum _ hj
  intro i _
  exact abs_nonneg _

namespace Real

/-- A nonempty finite maximum is bounded above by the sum of the absolute values. -/
lemma sup'_le_sum_abs {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} :
    s.sup' hs f ≤ ∑ i ∈ s, |f i| :=
  (le_abs_self _).trans (abs_sup'_le_sum hs f)

/-- The exponential of a nonempty finite maximum is bounded by the sum of the exponentials. -/
theorem exp_sup'_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    exp (s.sup' hs f) ≤ ∑ i ∈ s, exp (f i) := by
  simpa only [one_mul] using exp_mul_sup'_le_sum hs f 1

end Real

/-- For a nonnegative sequence `f`, the sum of `f (k + 1) + f (k + 2)` over `k < K`
is at most twice the sum of `f` over indices below `K + 2`. Each shifted index occurs
at most twice. -/
lemma sum_shifted_le_two_sum {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, (f (k + 1) + f (k + 2)) ≤
    2 * ∑ k ∈ Finset.range (K + 2), f k := by
  -- Split the sum: Σ (f(k+1) + f(k+2)) = Σ f(k+1) + Σ f(k+2)
  have hsplit : ∑ k ∈ Finset.range K, (f (k + 1) + f (k + 2)) =
      ∑ k ∈ Finset.range K, f (k + 1) + ∑ k ∈ Finset.range K, f (k + 2) :=
    Finset.sum_add_distrib
  rw [hsplit]
  -- Each shifted sum is a subset of the full range [0, K+2)
  have h1 : ∑ k ∈ Finset.range K, f (k + 1) ≤ ∑ k ∈ Finset.range (K + 2), f k := by
    -- Σ_{k<K} f(k+1) sums over f(1), f(2), ..., f(K)
    -- which is a subset of f(0), f(1), ..., f(K+1) = range (K+2)
    -- Reindex: the shifted range maps to {1, ..., K} ⊆ {0, ..., K+1}
    set s : Finset ℕ := Finset.map ⟨(· + 1), add_left_injective 1⟩ (Finset.range K) with hs_def
    have hbij : ∑ k ∈ Finset.range K, f (k + 1) = ∑ j ∈ s, f j := by
      rw [hs_def, Finset.sum_map]; rfl
    rw [hbij]
    have hsub : s ⊆ Finset.range (K + 2) := by
      intro x hx
      rw [hs_def] at hx
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    -- sum over subset ≤ sum over superset when extra terms are nonnegative
    have hdiff : ∑ j ∈ s, f j = ∑ j ∈ Finset.range (K + 2), f j -
        ∑ j ∈ (Finset.range (K + 2) \ s), f j := by
      rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff]
    have hnn : 0 ≤ ∑ j ∈ (Finset.range (K + 2) \ s), f j := Finset.sum_nonneg (fun i _ => hf i)
    linarith
  have h2 : ∑ k ∈ Finset.range K, f (k + 2) ≤ ∑ k ∈ Finset.range (K + 2), f k := by
    -- Σ_{k<K} f(k+2) sums over f(2), f(3), ..., f(K+1)
    -- which is a subset of f(0), f(1), ..., f(K+1) = range (K+2)
    set s : Finset ℕ := Finset.map ⟨(· + 2), add_left_injective 2⟩ (Finset.range K) with hs_def
    have hbij : ∑ k ∈ Finset.range K, f (k + 2) = ∑ j ∈ s, f j := by
      rw [hs_def, Finset.sum_map]; rfl
    rw [hbij]
    have hsub : s ⊆ Finset.range (K + 2) := by
      intro x hx
      rw [hs_def] at hx
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    have hdiff : ∑ j ∈ s, f j = ∑ j ∈ Finset.range (K + 2), f j -
        ∑ j ∈ (Finset.range (K + 2) \ s), f j := by
      rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff]
    have hnn : 0 ≤ ∑ j ∈ (Finset.range (K + 2) \ s), f j := Finset.sum_nonneg (fun i _ => hf i)
    linarith
  calc ∑ k ∈ Finset.range K, f (k + 1) + ∑ k ∈ Finset.range K, f (k + 2)
    _ ≤ ∑ k ∈ Finset.range (K + 2), f k + ∑ k ∈ Finset.range (K + 2), f k := add_le_add h1 h2
    _ = 2 * ∑ k ∈ Finset.range (K + 2), f k := by ring

end
