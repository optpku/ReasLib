/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Chenyi Li, Wanli Ma, Zichen Wang, ReasLib, ReasBook, Terence Tao
-/

module

public import Mathlib.Analysis.MeanInequalities
public import ReasLib.RingTheory.ElementarySymmetric
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean inequalities

Young's inequality bounds the product of two nonnegative real numbers
using powers whose exponents have reciprocals summing to one. The
weighted Kantorovich inequality bounds the product of the weighted mean
of positive numbers and the weighted mean of their reciprocals. The
bound depends only on the endpoints of an interval containing the
numbers, and the proof uses the secant bound for the reciprocal function.

For multisets of nonnegative reals, the product-form AM–GM inequality and the
top case of Maclaurin's inequality follow from Bernoulli's inequality applied
after normalization by the positive arithmetic mean of the tail. Multisets
count repeated entries with their multiplicities.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

namespace Real

/-- Young's inequality for nonnegative real bases `x` and `y` when the real exponents
satisfy `1 < p` and the reciprocal identity `p⁻¹ + q⁻¹ = 1`. -/
public theorem young_inequality_of_inv_add_inv_eq_one {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    x * y ≤ x ^ p / p + y ^ q / q :=
  Real.young_inequality_of_nonneg hx hy (Real.holderConjugate_iff.mpr ⟨hp, hpq⟩)

open scoped BigOperators

/-- The secant line through the endpoint values of `μ ↦ 1/μ`
dominates that convex function on the interval `[l, u]`. -/
private theorem one_div_le_endpoint_secant_of_mem_Icc
    {l u μ : ℝ}
    (hLambdaMinPos : 0 < l)
    (hLambdaOrder : l ≤ u)
    (hμ : μ ∈ Set.Icc l u) :
    μ⁻¹ ≤ (u + l - μ) / (u * l) := by
  -- Clear the positive denominator and reduce to the obvious nonnegativity of
  -- `(μ - l) * (u - μ)`.
  have hμPos : 0 < μ := lt_of_lt_of_le hLambdaMinPos hμ.1
  have hLambdaMaxPos : 0 < u := lt_of_lt_of_le hLambdaMinPos hLambdaOrder
  have hProduct := mul_nonneg (sub_nonneg.mpr hμ.1) (sub_nonneg.mpr hμ.2)
  field_simp [hμPos.ne', hLambdaMinPos.ne', hLambdaMaxPos.ne']
  nlinarith

/-- For positive endpoints `l ≤ u`, the product of the weighted means of values
`μ i ∈ [l, u]` and their reciprocals is at most `(u + l)^2 / (4 * u * l)`
when the weights are nonnegative and sum to one. -/
public theorem weighted_kantorovich_inequality
    {ι : Type*} [Fintype ι] {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (μ w : ι → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc l u)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (∑ i, μ i * w i) * (∑ i, (μ i)⁻¹ * w i) ≤ (u + l)^2 / (4 * u * l) := by
  let a : ℝ := ∑ i, μ i * w i
  let b : ℝ := ∑ i, (μ i)⁻¹ * w i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hl.le.trans (hμ i).1) (hw i)
  have hNumerator :
      ∑ i, (u + l - μ i) * w i =
        u + l - a := by
    -- The weighted secant numerator collapses to the weighted average `a`.
    calc
      ∑ i, (u + l - μ i) * w i =
          ∑ i, ((u + l) * w i -
            μ i * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (u + l) * w i -
            ∑ i, μ i * w i := by
        rw [Finset.sum_sub_distrib]
      _ = (u + l) * ∑ i, w i -
            ∑ i, μ i * w i := by
        rw [Finset.mul_sum]
      _ = u + l - a := by
        simp [a, hw_sum]
  have hb_le : b ≤ (u + l - a) / (u * l) := by
    -- Sum the scalar secant bounds against the nonnegative weights `w`.
    calc
      b = ∑ i, (μ i)⁻¹ * w i := by
        rfl
      _ ≤ ∑ i,
            ((u + l - μ i) /
              (u * l)) * w i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (one_div_le_endpoint_secant_of_mem_Icc hl hlu (hμ i)) (hw i)
      _ = (∑ i,
            (u + l - μ i) * w i) /
            (u * l) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (u + l - a) / (u * l) := by
        rw [hNumerator]
  have hPeak : a * (u + l - a) ≤ (u + l)^2 / 4 := by
    have h := four_mul_le_sq_add a (u + l - a)
    have hsum : a + (u + l - a) = u + l := by ring
    rw [hsum] at h
    linarith
  have hden : 0 ≤ u * l := mul_nonneg (hl.le.trans hlu) hl.le
  change a * b ≤ _
  calc
    a * b ≤ a * ((u + l - a) / (u * l)) := mul_le_mul_of_nonneg_left hb_le ha
    _ = (a * (u + l - a)) / (u * l) := by ring
    _ ≤ ((u + l)^2 / 4) / (u * l) := div_le_div_of_nonneg_right hPeak hden
    _ = (u + l)^2 / (4 * u * l) := by rw [div_div, mul_assoc]

end Real

namespace Multiset

variable {a : ℝ}

/-! ### The two Bernoulli steps -/

/-- For a nonnegative real `a` and a positive real `u`, the product `a * u ^ N`
is at most the arithmetic mean of `a` and `N` copies of `u` raised to `N + 1`.
Dividing by `u ^ (N + 1)` reduces the bound to Bernoulli’s inequality. -/
private lemma amgm_step (N : ℕ) {u : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    a * u ^ N ≤ ((a + N * u) / (N + 1)) ^ (N + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set w : ℝ := (a + N * u) / ((N + 1) * u) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hbase : (a + (N : ℝ) * u) / ((N : ℝ) + 1) = w * u := by
    rw [hw]; field_simp
  have hber : 1 + ((N : ℝ) + 1) * (w - 1) ≤ w ^ (N + 1) := by
    have := one_add_mul_le_pow (a := w - 1) (by linarith) (N + 1)
    simpa using this
  have hau : a / u = ((N : ℝ) + 1) * w - N := by
    rw [hw]; field_simp; ring
  have hkey : a / u ≤ w ^ (N + 1) := by linarith [hber]
  rw [hbase, mul_pow]
  have : a ≤ w ^ (N + 1) * u := by
    rw [div_le_iff₀ hu] at hkey; linarith
  calc a * u ^ N ≤ (w ^ (N + 1) * u) * u ^ N := by
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = w ^ (N + 1) * u ^ (N + 1) := by ring

/-- For a positive real `u`, a nonnegative real `a`, and `N ≥ 1`, the degree-`N`
elementary symmetric sum of `a` and `N` copies of `u` is at most `N + 1` times
their arithmetic mean to the power `N`. -/
private lemma maclaurin_step (N : ℕ) (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    u ^ N + N * a * u ^ (N - 1) ≤ ((N : ℝ) + 1) * ((a + N * u) / (N + 1)) ^ N := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set w : ℝ := (a + N * u) / ((N + 1) * u) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hbase : (a + (N : ℝ) * u) / ((N : ℝ) + 1) = w * u := by
    rw [hw]; field_simp
  have hber : 1 + (N : ℝ) * (w - 1) ≤ w ^ N := by
    have := one_add_mul_le_pow (a := w - 1) (by linarith) N
    simpa using this
  have hau : a / u = ((N : ℝ) + 1) * w - N := by
    rw [hw]; field_simp; ring
  -- `u ^ N = u ^ (N-1) * u`
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hpow : u ^ (m + 1) = u ^ m * u := by ring
  rw [hbase, mul_pow]
  simp only [Nat.add_sub_cancel]
  push_cast
  have hkey : 1 + ((m : ℝ) + 1) * (a / u) ≤ ((m : ℝ) + 1 + 1) * w ^ (m + 1) := by
    push_cast at hber hau ⊢
    nlinarith [hber, hau]
  have humpos : (0 : ℝ) < u ^ m := by positivity
  have := mul_le_mul_of_nonneg_right hkey humpos.le
  calc u ^ (m + 1) + ((m : ℝ) + 1) * a * u ^ m
      = (1 + ((m : ℝ) + 1) * (a / u)) * u ^ m * u := by field_simp; ring
    _ ≤ (((m : ℝ) + 1 + 1) * w ^ (m + 1)) * u ^ m * u := by
        exact mul_le_mul_of_nonneg_right this hu.le
    _ = ((m : ℝ) + 1 + 1) * (w ^ (m + 1) * u ^ (m + 1)) := by ring

/-! ### AM–GM -/

/-- The product of a multiset of nonnegative reals is at most its arithmetic mean
raised to its cardinality. The empty multiset gives equality. -/
public theorem prod_le_mean_pow : ∀ (s : Multiset ℝ), (∀ x ∈ s, 0 ≤ x) →
    s.prod ≤ (s.sum / s.card) ^ s.card := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro hs
    have ha : 0 ≤ a := hs a (mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hs x (mem_cons_of_mem hx)
    have hIH := ih ht
    have htsum : 0 ≤ t.sum := Multiset.sum_nonneg ht
    have htprod : 0 ≤ t.prod := Multiset.prod_nonneg ht
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.prod_cons, Nat.cast_add,
      Nat.cast_one]
    rcases Nat.eq_zero_or_pos t.card with hc | hc
    · -- `t` is empty
      have ht0 : t = 0 := Multiset.card_eq_zero.1 hc
      subst ht0
      simp
    · have hcpos : (0 : ℝ) < t.card := by exact_mod_cast hc
      set u : ℝ := t.sum / t.card with hu
      have hu0 : 0 ≤ u := by rw [hu]; positivity
      have hsum : t.sum = t.card * u := by rw [hu]; field_simp
      rcases eq_or_lt_of_le hu0 with hz | hupos
      · -- `u = 0` forces `t.prod = 0`
        have hzero : t.prod = 0 := by
          have : t.prod ≤ u ^ t.card := hIH
          rw [← hz] at this
          have h0 : (0 : ℝ) ^ t.card = 0 := zero_pow (by omega)
          rw [h0] at this
          linarith
        rw [hzero, mul_zero]
        positivity
      · have hstep := amgm_step (a := a) t.card hupos ha
        calc a * t.prod ≤ a * u ^ t.card := mul_le_mul_of_nonneg_left hIH ha
          _ ≤ ((a + t.card * u) / (t.card + 1)) ^ (t.card + 1) := hstep
          _ = ((a + t.sum) / (t.card + 1)) ^ (t.card + 1) := by rw [hsum]

/-! ### Maclaurin -/

/-- The top case of Maclaurin's inequality for a nonempty multiset of nonnegative
reals. Its degree-`N - 1` elementary symmetric sum is at most `N` times its
arithmetic mean to the power `N - 1`, where `N` is its cardinality. -/
public theorem esymm_card_pred_le : ∀ (s : Multiset ℝ), (∀ x ∈ s, 0 ≤ x) → s ≠ 0 →
    s.esymm (s.card - 1) ≤ s.card * (s.sum / s.card) ^ (s.card - 1) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _ h; exact absurd rfl h
  | cons a t ih =>
    intro hs _
    have ha : 0 ≤ a := hs a (mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hs x (mem_cons_of_mem hx)
    have htsum : 0 ≤ t.sum := Multiset.sum_nonneg ht
    have htprod : 0 ≤ t.prod := Multiset.prod_nonneg ht
    have hamgm := Multiset.prod_le_mean_pow t ht
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [Multiset.esymm]
    · have hc : 0 < t.card := Multiset.card_pos.2 ht0
      have hcpos : (0 : ℝ) < t.card := by exact_mod_cast hc
      have hIH := ih ht ht0
      rw [esymm_card_cons a t ht0]
      set u : ℝ := t.sum / t.card with hu
      have hu0 : 0 ≤ u := by rw [hu]; positivity
      have hsum : t.sum = t.card * u := by rw [hu]; field_simp
      rcases eq_or_lt_of_le hu0 with hz | hupos
      · -- `u = 0`
        have hzero : t.prod = 0 := by
          have h0 : (0 : ℝ) ^ t.card = 0 := zero_pow (by omega)
          rw [← hz, h0] at hamgm
          linarith
        have hsum0 : t.sum = 0 := by rw [hsum, ← hz, mul_zero]
        rw [hzero, hsum0, zero_add, add_zero]
        rcases Nat.lt_or_ge t.card 2 with h1 | h2
        · -- `card t = 1`
          have hc1 : t.card = 1 := by omega
          have he0 : t.esymm (t.card - 1) = 1 := by
            rw [hc1]
            simp [Multiset.esymm]
          rw [he0, hc1]
          norm_num
          linarith
        · -- `card t ≥ 2`
          have hz0 : (0 : ℝ) ^ (t.card - 1) = 0 := zero_pow (by omega)
          rw [← hz, hz0, mul_zero] at hIH
          have : a * t.esymm (t.card - 1) ≤ 0 := by nlinarith [hIH, ha]
          have hrhs : (0 : ℝ) ≤ ((t.card : ℝ) + 1) * (a / ((t.card : ℝ) + 1)) ^ t.card := by
            positivity
          linarith
      · have hstep := maclaurin_step (a := a) t.card hc hupos ha
        calc t.prod + a * t.esymm (t.card - 1)
            ≤ u ^ t.card + a * ((t.card : ℝ) * u ^ (t.card - 1)) := by
              have h2 : a * t.esymm (t.card - 1) ≤ a * ((t.card : ℝ) * u ^ (t.card - 1)) :=
                mul_le_mul_of_nonneg_left hIH ha
              linarith [hamgm]
          _ = u ^ t.card + (t.card : ℝ) * a * u ^ (t.card - 1) := by ring
          _ ≤ ((t.card : ℝ) + 1) * ((a + t.card * u) / (t.card + 1)) ^ t.card := hstep
          _ = ((t.card : ℝ) + 1) * ((a + t.sum) / ((t.card : ℝ) + 1)) ^ t.card := by rw [hsum]

/-- For a nonempty multiset of nonnegative reals, the sum of the products
omitting one occurrence is at most the cardinality times the mean square raised
to the exponent `(N - 1) / 2`, where `N` is the cardinality. -/
public theorem sumEraseProd_le_meanSquare (b : Multiset ℝ)
    (hb : ∀ x ∈ b, 0 ≤ x) (hb0 : b ≠ 0) :
    b.sumEraseProd ≤ (b.card : ℝ) *
      ((b.map (fun x => x ^ 2)).sum / (b.card : ℝ)) ^ (((b.card : ℝ) - 1) / 2) := by
  have hc : 0 < b.card := card_pos.mpr hb0
  have hN : (0 : ℝ) < b.card := by exact_mod_cast hc
  have hmean : 0 ≤ b.sum / (b.card : ℝ) := div_nonneg (sum_nonneg hb) hN.le
  have hsq : 0 ≤ (b.map (fun x => x ^ 2)).sum / (b.card : ℝ) := by
    refine div_nonneg (Multiset.sum_nonneg ?_) hN.le
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact sq_nonneg v
  have hsum : (∑ i ∈ b.toEnumFinset, i.1) = b.sum :=
    congrArg Multiset.sum b.map_toEnumFinset_fst
  have hsquares : (∑ i ∈ b.toEnumFinset, i.1 ^ 2) = (b.map (fun x => x ^ 2)).sum := by
    change (b.toEnumFinset.val.map (fun i => i.1 ^ 2)).sum = _
    simpa only [Multiset.map_map, Function.comp_def] using
      congrArg (fun s : Multiset ℝ => (s.map (fun x => x ^ 2)).sum) b.map_toEnumFinset_fst
  have hcs : b.sum ^ 2 ≤ (b.map (fun x => x ^ 2)).sum * (b.card : ℝ) := by
    simpa only [mul_one, one_pow, hsum, hsquares, Finset.sum_const, nsmul_eq_mul,
      card_toEnumFinset] using Finset.sum_mul_sq_le_sq_mul_sq b.toEnumFinset Prod.fst (fun _ => (1 : ℝ))
  have hroot : b.sum / (b.card : ℝ) ≤ Real.sqrt ((b.map (fun x => x ^ 2)).sum / (b.card : ℝ)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hsq, div_pow]
    calc
      _ ≤ ((b.map (fun x => x ^ 2)).sum * (b.card : ℝ)) / (b.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = _ := by field_simp
  have hexp : ((b.card - 1 : ℕ) : ℝ) = (b.card : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ b.card from hc), Nat.cast_one]
  rw [sumEraseProd_eq_esymm b hb0]
  refine (esymm_card_pred_le b hb hb0).trans (mul_le_mul_of_nonneg_left ?_ hN.le)
  calc
    _ ≤ Real.sqrt ((b.map (fun x => x ^ 2)).sum / (b.card : ℝ)) ^ (b.card - 1) :=
      pow_le_pow_left₀ hmean hroot _
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsq, hexp]
      congr 1
      ring

end Multiset
