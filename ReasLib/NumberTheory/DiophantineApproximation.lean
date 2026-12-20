/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Irrational

/-!
# Diophantine approximation of real numbers

A real number has Diophantine exponent `τ` if its distance from every rational
`p/q` with positive denominator is bounded below by `c / q^τ` for a single
constant `c > 0`. A real number is Diophantine exactly when it has such a bound
for some exponent greater than one.

For every fixed `τ > 2` the bound holds for Lebesgue-almost every real number.
Any exception is either rational or admits Liouville approximation of exponent
`τ`. Both sets have measure zero. The module also gives a measure-zero result
on the unit interval for points with infinitely many approximating pairs of
positive numerators and denominators at this rate.
-/

@[expose] public section

namespace Real

/-- For a point in the closed unit interval, rational approximation pairs with bounded positive
denominator and a fixed power-error bound form a finite set. -/
private lemma finite_rationalApproximation_pairs_of_denominator_le
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} :
    ({aq : ℕ × ℕ |
      0 < aq.1 ∧ 0 < aq.2 ∧ aq.2 ≤ N ∧
      |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}).Finite := by
  let M : ℕ := Nat.ceil ((N : ℝ) * (1 + c))
  refine ((Set.finite_Icc (1 : ℕ) M).prod (Set.finite_Icc (1 : ℕ) N)).subset ?_
  intro aq haq
  rcases haq with ⟨ha_pos, hq_pos, hq_leN, hdist⟩
  refine ⟨?_, ?_⟩
  · refine ⟨Nat.succ_le_iff.2 ha_pos, ?_⟩
    have hqposR : (0 : ℝ) < (aq.2 : ℝ) := by exact_mod_cast hq_pos
    have hqge1R : (1 : ℝ) ≤ (aq.2 : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hq_pos)
    have hp_nonneg : (0 : ℝ) ≤ p := by linarith
    have hqpow_ge1 : (1 : ℝ) ≤ (aq.2 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hqge1R hp_nonneg
    have hqpow_pos : (0 : ℝ) < (aq.2 : ℝ) ^ p := by
      exact Real.rpow_pos_of_pos hqposR p
    have hc_le : c / (aq.2 : ℝ) ^ p ≤ c := by
      have hmul : c ≤ c * ((aq.2 : ℝ) ^ p) := by nlinarith [le_of_lt hc, hqpow_ge1]
      exact (div_le_iff₀ hqpow_pos).2 hmul
    have hsub : (aq.1 : ℝ) / (aq.2 : ℝ) - x ≤ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| := by
      have htmp : -(x - (aq.1 : ℝ) / (aq.2 : ℝ)) ≤ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| :=
        neg_le_abs (x - (aq.1 : ℝ) / (aq.2 : ℝ))
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htmp
    have hratio_le : (aq.1 : ℝ) / (aq.2 : ℝ) ≤ 1 + c := by
      have hx_le1 : x ≤ 1 := hx01.2
      have h1 : (aq.1 : ℝ) / (aq.2 : ℝ) ≤ x + c / (aq.2 : ℝ) ^ p := by
        linarith
      have h2 : x + c / (aq.2 : ℝ) ^ p ≤ 1 + c := by
        nlinarith [hx_le1, hc_le]
      exact le_trans h1 h2
    have hmul_le : ((aq.1 : ℝ) / (aq.2 : ℝ)) * (aq.2 : ℝ) ≤ (1 + c) * (aq.2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hratio_le hqposR.le
    have hqne : (aq.2 : ℝ) ≠ 0 := ne_of_gt hqposR
    have ha_le_q : (aq.1 : ℝ) ≤ (1 + c) * (aq.2 : ℝ) := by
      calc
        (aq.1 : ℝ) = ((aq.1 : ℝ) / (aq.2 : ℝ)) * (aq.2 : ℝ) := by field_simp [hqne]
        _ ≤ (1 + c) * (aq.2 : ℝ) := hmul_le
    have hq_leN_R : (aq.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq_leN
    have h1c_nonneg : (0 : ℝ) ≤ 1 + c := by linarith
    have hmul_qN : (1 + c) * (aq.2 : ℝ) ≤ (1 + c) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hq_leN_R h1c_nonneg
    have ha_le_NR : (aq.1 : ℝ) ≤ (N : ℝ) * (1 + c) := by
      calc
        (aq.1 : ℝ) ≤ (1 + c) * (aq.2 : ℝ) := ha_le_q
        _ ≤ (1 + c) * (N : ℝ) := hmul_qN
        _ = (N : ℝ) * (1 + c) := by ring
    have ha_le_ceil : (aq.1 : ℝ) ≤ (Nat.ceil ((N : ℝ) * (1 + c)) : ℝ) :=
      le_trans ha_le_NR (Nat.le_ceil _)
    exact_mod_cast ha_le_ceil
  · exact ⟨Nat.succ_le_iff.2 hq_pos, hq_leN⟩

/-- Infinitely many positive rational approximation pairs for a nonrational point in the
closed unit interval imply the corresponding Liouville approximation property. -/
private lemma liouvilleWith_of_infinite_rationalApproximation_pairs
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (hInf : Set.Infinite
      {aq : ℕ × ℕ |
        0 < aq.1 ∧ 0 < aq.2 ∧ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}) :
    LiouvilleWith p x := by
  let S : Set (ℕ × ℕ) :=
    {aq : ℕ × ℕ |
      0 < aq.1 ∧ 0 < aq.2 ∧ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}
  have hSInf : S.Infinite := by
    simpa [S] using hInf
  let T : Set ℕ :=
    {q : ℕ | ∃ a : ℕ, 0 < a ∧ 0 < q ∧ |x - (a : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ p}
  have hTInf : T.Infinite := by
    by_contra hTFinite
    have hTF : T.Finite := Set.not_infinite.mp hTFinite
    rcases hTF.bddAbove with ⟨N, hN⟩
    have hSsubset : S ⊆
        {aq : ℕ × ℕ |
          0 < aq.1 ∧ 0 < aq.2 ∧ aq.2 ≤ N ∧
            |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p} := by
      intro aq haq
      rcases haq with ⟨ha_pos, hq_pos, hdist⟩
      have hq_mem_T : aq.2 ∈ T := by
        exact ⟨aq.1, ha_pos, hq_pos, hdist⟩
      exact ⟨ha_pos, hq_pos, hN hq_mem_T, hdist⟩
    have hSF : S.Finite :=
      (finite_rationalApproximation_pairs_of_denominator_le
        (hp := hp) (hc := hc) (hx01 := hx01) (N := N)).subset hSsubset
    exact hSInf hSF
  refine ⟨c + 1, ?_⟩
  refine (Nat.frequently_atTop_iff_infinite.2 hTInf).mono ?_
  intro q hqT
  rcases hqT with ⟨a, ha_pos, hq_pos, hle⟩
  refine ⟨(a : ℤ), ?_, ?_⟩
  · intro hEq
    apply hx_nonrat
    refine ⟨(a : ℚ) / q, ?_⟩
    simpa [Rat.cast_div] using hEq.symm
  · have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ p := Real.rpow_pos_of_pos hqposR p
    have hltc : c < c + 1 := by linarith
    have hlt_div : c / (q : ℝ) ^ p < (c + 1) / (q : ℝ) ^ p := by
      exact div_lt_div_of_pos_right hltc hqpow_pos
    have hle' : |x - ((a : ℤ) : ℝ) / (q : ℝ)| ≤ c / (q : ℝ) ^ p := by
      simpa using hle
    exact lt_of_le_of_lt hle' hlt_div

/-- The set of real numbers with Liouville approximation exponent greater than two has measure zero. -/
lemma volume_setOf_liouvilleWith_eq_zero
    {p : ℝ} (hp : 2 < p) :
    MeasureTheory.volume {x : ℝ | LiouvilleWith p x} = 0 := by
  have hsubset : {x : ℝ | LiouvilleWith p x} ⊆
      ⋃ r : ℝ, ⋃ (_hr : 2 < r), {x : ℝ | LiouvilleWith r x} := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, hx⟩⟩
  exact MeasureTheory.measure_mono_null hsubset volume_iUnion_setOfPred_liouvilleWith

/-- The points of the closed unit interval with infinitely many positive rational pairs
with error at most a fixed positive constant divided by a power greater than two form a null set. -/
theorem volume_infinite_rationalApproximation_pairs_eq_zero
    {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    MeasureTheory.volume
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          Set.Infinite
            {aq : ℕ × ℕ |
              0 < aq.1 ∧ 0 < aq.2 ∧
                |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}} = 0 := by
  let E : Set ℝ :=
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        Set.Infinite
          {aq : ℕ × ℕ |
            0 < aq.1 ∧ 0 < aq.2 ∧
              |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}}
  let R : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hEsubset : E ⊆ R ∪ {x : ℝ | LiouvilleWith p x} := by
    intro x hxE
    rcases hxE with ⟨hx01, hInf⟩
    by_cases hxRat : x ∈ R
    · exact Or.inl hxRat
    · exact Or.inr
        (liouvilleWith_of_infinite_rationalApproximation_pairs
          (hp := hp) (hc := hc) (hx01 := hx01) (hx_nonrat := hxRat) (hInf := hInf))
  have hRnull : MeasureTheory.volume R = 0 := by
    exact Set.Countable.measure_zero (Set.countable_range ((↑) : ℚ → ℝ)) MeasureTheory.volume
  have hLnull : MeasureTheory.volume {x : ℝ | LiouvilleWith p x} = 0 := by
    exact volume_setOf_liouvilleWith_eq_zero (hp := hp)
  have hUnionNull : MeasureTheory.volume (R ∪ {x : ℝ | LiouvilleWith p x}) = 0 := by
    rw [MeasureTheory.measure_union_null hRnull hLnull]
  exact MeasureTheory.measure_mono_null hEsubset hUnionNull

/-- A real number has Diophantine exponent τ if a positive constant uniformly bounds
its distance from every integer numerator over a positive natural denominator below by c / q^τ. -/
def HasDiophantineExponent (τ : ℝ) (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ

/-- Increasing the exponent preserves a uniform Diophantine lower bound. -/
lemma HasDiophantineExponent.mono
    {τ τ' x : ℝ} (hτ : τ ≤ τ') :
    HasDiophantineExponent τ x →
      HasDiophantineExponent τ' x := by
  intro hx
  rcases hx with ⟨c, hc, hbound⟩
  refine ⟨c, hc, ?_⟩
  intro p q hq
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hq)
  have hqpow : (q : ℝ) ^ τ ≤ (q : ℝ) ^ τ' := by
    exact Real.rpow_le_rpow_of_exponent_le hqge1 hτ
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hqpow_pos : 0 < (q : ℝ) ^ τ := by
    exact Real.rpow_pos_of_pos hqpos τ
  have hdiv : c / (q : ℝ) ^ τ' ≤ c / (q : ℝ) ^ τ := by
    exact div_le_div_of_nonneg_left hc.le hqpow_pos hqpow
  calc
    |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := hbound p q hq
    _ ≥ c / (q : ℝ) ^ τ' := hdiv

/-- Positive natural denominators can equivalently be specified as nonzero natural denominators. -/
lemma hasDiophantineExponent_iff_ne_zero
    {τ x : ℝ} :
    HasDiophantineExponent τ x ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  constructor
  · intro hx
    rcases hx with ⟨c, hc, hbound⟩
    refine ⟨c, hc, ?_⟩
    intro p q hq
    exact hbound p q (Nat.pos_of_ne_zero hq)
  · intro hx
    rcases hx with ⟨c, hc, hbound⟩
    refine ⟨c, hc, ?_⟩
    intro p q hq
    exact hbound p q (Nat.ne_of_gt hq)

/-- A uniform weak Diophantine lower bound has a positive constant giving strict lower bounds. -/
lemma HasDiophantineExponent.exists_strict_bound
    {τ x : ℝ} :
    HasDiophantineExponent τ x →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| > c / (q : ℝ) ^ τ := by
  intro hx
  rcases hx with ⟨c, hc, hbound⟩
  refine ⟨c / 2, by linarith, ?_⟩
  intro p q hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ τ := Real.rpow_pos_of_pos hqpos τ
  have hhalf_lt : (c / 2) / (q : ℝ) ^ τ < c / (q : ℝ) ^ τ := by
    have hlt : c / 2 < c := by linarith
    exact div_lt_div_of_pos_right hlt hqpow_pos
  exact lt_of_lt_of_le hhalf_lt (hbound p q hq)

/-- A real number is Diophantine if some positive exponent and positive constant give
strict lower bounds for its distance from all rational numbers with nonzero integer denominators. -/
def IsDiophantine (x : ℝ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
      |x - (a : ℝ) / (q : ℝ)| > C / (Int.natAbs q : ℝ) ^ p

/-- Strict integer-denominator Diophantine bounds are equivalent to weak bounds
with a positive exponent and positive constant. -/
lemma isDiophantine_iff_exists_non_strict_bound
    {x : ℝ} :
    IsDiophantine x ↔
      ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
        ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
          |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p := by
  constructor
  · intro hx
    rcases hx with ⟨p, C, hp, hC, hbound⟩
    refine ⟨p, C, hp, hC, ?_⟩
    intro q hq a
    exact le_of_lt (hbound q hq a)
  · intro hx
    rcases hx with ⟨p, C, hp, hC, hbound⟩
    have hC_half_pos : 0 < C / 2 := by
      linarith
    refine ⟨p, C / 2, hp, hC_half_pos, ?_⟩
    intro q hq a
    have hnatAbs_pos : 0 < Int.natAbs q := Int.natAbs_pos.2 hq
    have hnatAbs_real_pos : (0 : ℝ) < (Int.natAbs q : ℝ) := by
      exact_mod_cast hnatAbs_pos
    have hpow_pos : (0 : ℝ) < (Int.natAbs q : ℝ) ^ p := by
      exact Real.rpow_pos_of_pos hnatAbs_real_pos p
    have hhalf_lt :
        (C / 2) / (Int.natAbs q : ℝ) ^ p < C / (Int.natAbs q : ℝ) ^ p := by
      have hC_half_lt : C / 2 < C := by
        linarith
      exact div_lt_div_of_pos_right hC_half_lt hpow_pos
    exact lt_of_lt_of_le hhalf_lt (hbound q hq a)

/-- Multiplying an integer numerator by the denominator sign and replacing the denominator
by its natural absolute value preserves the rational quotient. -/
private lemma signed_numerator_div_natAbs
    (a q : ℤ) (hq : q ≠ 0) :
    ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ) = (a : ℝ) / (q : ℝ) := by
  rcases lt_or_gt_of_ne hq with hqneg | hqpos
  · have hsign : Int.sign q = -1 := Int.sign_eq_neg_one_of_neg hqneg
    have hqreal_neg : (q : ℝ) < 0 := by
      exact_mod_cast hqneg
    have habs : |(q : ℝ)| = -(q : ℝ) := by
      simp [abs_of_neg hqreal_neg]
    have hnatAbs : (Int.natAbs q : ℝ) = -(q : ℝ) := by
      simpa [habs] using (Nat.cast_natAbs (α := ℝ) q)
    calc
      ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ)
          = (-(a : ℝ)) / (-(q : ℝ)) := by
              simp [hsign, hnatAbs]
      _ = (a : ℝ) / (q : ℝ) := by simp
  · have hsign : Int.sign q = 1 := Int.sign_eq_one_of_pos hqpos
    have hqreal_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hqpos
    have habs : |(q : ℝ)| = (q : ℝ) := by
      simp [abs_of_pos hqreal_pos]
    have hnatAbs : (Int.natAbs q : ℝ) = (q : ℝ) := by
      simpa [habs] using (Nat.cast_natAbs (α := ℝ) q)
    simp [hsign, hnatAbs]

/-- A real number is Diophantine if and only if it has some positive Diophantine exponent. -/
lemma isDiophantine_iff_exists_positive_exponent
    {x : ℝ} :
    IsDiophantine x ↔
      ∃ τ : ℝ, 0 < τ ∧ HasDiophantineExponent τ x := by
  constructor
  · intro hx
    rcases hx with ⟨τ, C, hτ_pos, hC_pos, hbound⟩
    refine ⟨τ, hτ_pos, ?_⟩
    refine ⟨C, hC_pos, ?_⟩
    intro p q hq_pos
    have hq_int_ne : (q : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hq_pos)
    have hbound_int :
        |x - (p : ℝ) / ((q : ℤ) : ℝ)| > C / ((Int.natAbs (q : ℤ) : ℕ) : ℝ) ^ τ := by
      simpa using hbound (q : ℤ) hq_int_ne p
    have hbound_nat : |x - (p : ℝ) / (q : ℝ)| > C / (q : ℝ) ^ τ := by
      simpa [Int.natAbs_natCast] using hbound_int
    exact le_of_lt hbound_nat
  · rintro ⟨τ, hτ, hx⟩
    rcases HasDiophantineExponent.exists_strict_bound
        (τ := τ) (x := x) hx with ⟨C, hC_pos, hstrict⟩
    refine ⟨τ, C, hτ, hC_pos, ?_⟩
    intro q hq a
    have hnatAbs_pos : 0 < Int.natAbs q := Int.natAbs_pos.2 hq
    have hstrict_natAbs :
        |x - ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ)| >
          C / (Int.natAbs q : ℝ) ^ τ := by
      exact hstrict (a * Int.sign q) (Int.natAbs q) hnatAbs_pos
    have hrewrite :
        ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ) = (a : ℝ) / (q : ℝ) := by
      exact signed_numerator_div_natAbs a q hq
    rw [← hrewrite]
    exact hstrict_natAbs

/-- A real number is Diophantine if and only if it has a Diophantine exponent greater than one. -/
lemma isDiophantine_iff_exists_exponent_gt_one
    {x : ℝ} :
    IsDiophantine x ↔
      ∃ τ : ℝ, 1 < τ ∧ HasDiophantineExponent τ x := by
  constructor
  · intro hx
    rcases isDiophantine_iff_exists_positive_exponent.mp hx with ⟨τ, hτ, hbound⟩
    refine ⟨τ + 1, by linarith, ?_⟩
    exact HasDiophantineExponent.mono (by linarith : τ ≤ τ + 1) hbound
  · rintro ⟨τ, hτ, hbound⟩
    exact isDiophantine_iff_exists_positive_exponent.mpr ⟨τ, by linarith, hbound⟩

/-- Almost every real number for `μ` is Diophantine if and only if almost every point
has a Diophantine exponent greater than one. The exponent may depend on the point. -/
lemma ae_isDiophantine_iff_exists_exponent_gt_one (μ : MeasureTheory.Measure ℝ) :
    (∀ᵐ x ∂μ, IsDiophantine x) ↔
      (∀ᵐ x ∂μ, ∃ τ : ℝ, 1 < τ ∧ HasDiophantineExponent τ x) := by
  constructor
  · exact fun h => h.mono fun _ hx => isDiophantine_iff_exists_exponent_gt_one.mp hx
  · exact fun h => h.mono fun _ hx => isDiophantine_iff_exists_exponent_gt_one.mpr hx

/-- A real number is Diophantine if and only if there are an exponent greater than one
and a positive constant giving a uniform lower bound over all integer numerators and
positive natural denominators. -/
lemma isDiophantine_iff_exists_exponent_gt_one_and_bound {x : ℝ} :
    IsDiophantine x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  rw [isDiophantine_iff_exists_exponent_gt_one]
  simp only [HasDiophantineExponent]
  constructor
  · rintro ⟨τ, hτ, c, hc, hbound⟩
    exact ⟨τ, c, hτ, hc, hbound⟩
  · rintro ⟨τ, c, hτ, hc, hbound⟩
    exact ⟨τ, hτ, c, hc, hbound⟩

/-- A fixed Diophantine exponent holds almost everywhere for `μ` if and only if the
set of real numbers failing the bound has `μ`-measure zero. -/
lemma ae_hasDiophantineExponent_iff (μ : MeasureTheory.Measure ℝ) {τ : ℝ} :
    (∀ᵐ x ∂μ, HasDiophantineExponent τ x) ↔
      μ {x : ℝ | ¬ HasDiophantineExponent τ x} = 0 :=
  MeasureTheory.ae_iff

/-- Every rational number fails a fixed-exponent
Diophantine lower bound with a strictly positive constant. -/
lemma not_hasDiophantineExponent_int_div_nat
    {τ : ℝ} (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ¬ HasDiophantineExponent τ ((p : ℝ) / (q : ℝ)) := by
  intro hx
  rcases hx with ⟨c, hc, hbound⟩
  have hbound_self :
      |((p : ℝ) / (q : ℝ)) - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := hbound p q hq
  have hle_zero : c / (q : ℝ) ^ τ ≤ 0 := by
    have hge_zero : (0 : ℝ) ≥ c / (q : ℝ) ^ τ := by
      simpa using hbound_self
    exact hge_zero
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ τ := rpow_pos_of_pos hq_pos_real τ
  have hdiv_pos : 0 < c / (q : ℝ) ^ τ := div_pos hc hpow_pos
  exact (not_le_of_gt hdiv_pos) hle_zero

/-- Every rational number lies in the complement of the
fixed-exponent Diophantine set. -/
lemma not_hasDiophantineExponent_ratCast
    {τ : ℝ} (r : ℚ) :
    ¬ HasDiophantineExponent τ (r : ℝ) := by
  have hr : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
    exact_mod_cast (Rat.num_div_den r)
  have hrat : ¬ HasDiophantineExponent τ ((r.num : ℝ) / (r.den : ℝ)) := by
    exact not_hasDiophantineExponent_int_div_nat
      (τ := τ) (p := r.num) (q := r.den) (hq := Rat.den_pos r)
  simpa [hr] using hrat

/-- Negating the fixed-exponent Diophantine lower-bound is
equivalent to saying that every positive constant is violated by some rational
approximation. -/
lemma not_hasDiophantineExponent_iff
    {τ x : ℝ} :
    ¬ HasDiophantineExponent τ x ↔
      ∀ c : ℝ, 0 < c →
        ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
          |x - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ τ := by
  constructor
  · intro hnot c hc
    by_contra hcontra
    have hbound :
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
      intro p q hq
      have hnotlt :
          ¬ |x - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ τ := by
        intro hlt
        exact hcontra ⟨p, q, hq, hlt⟩
      exact le_of_not_gt hnotlt
    exact hnot ⟨c, hc, hbound⟩
  · intro hforall hdioph
    rcases hdioph with ⟨c, hc, hbound⟩
    rcases hforall c hc with ⟨p, q, hq, hlt⟩
    exact (not_lt_of_ge (hbound p q hq)) hlt

/-- A nonrational real has a uniform positive lower bound for
`|x - p/q|` against all integers `p` and all positive denominators `q ≤ N`; with
`τ ≥ 0`, this yields a bound of the form `c / q^τ`. -/
lemma exists_pos_rational_error_bound_of_denom_le
    {τ x : ℝ} (hτ : 0 ≤ τ)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → q ≤ N →
        c / (q : ℝ) ^ τ ≤ |x - (p : ℝ) / (q : ℝ)| := by
  have hx_ne_rat : ∀ q : ℚ, x ≠ (q : ℝ) := by
    intro q hq
    exact hx_nonrat ⟨q, hq.symm⟩
  have hx_irr : Irrational x := by
    refine (irrational_iff_ne_rational x).2 ?_
    intro a b hb
    have hq : x ≠ (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := hx_ne_rat ((a : ℚ) / (b : ℚ))
    have hcast : ((((a : ℚ) / (b : ℚ)) : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
      norm_cast
    simpa [hcast] using hq
  let S : Set ℝ :=
    {ε : ℝ | ∀ q : ℕ, q ≤ N → ∀ p : ℤ, ε ≤ dist x ((p : ℝ) / (q : ℝ))}
  have hS_nhds : S ∈ nhds (0 : ℝ) := by
    simpa only [S] using
      (Filter.eventually_iff.mp (hx_irr.eventually_forall_le_dist_cast_div_of_denom_le N))
  rcases Metric.mem_nhds_iff.mp hS_nhds with ⟨ε, hεpos, hεball⟩
  have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_eq]
    have hhalf_nonneg : 0 ≤ ε / 2 := by linarith
    have habs : |ε / 2| = ε / 2 := abs_of_nonneg hhalf_nonneg
    rw [sub_zero, habs]
    linarith
  have hhalf_in_S : ε / 2 ∈ S := hεball hhalf_mem
  have hhalf_pos : 0 < ε / 2 := by linarith
  refine ⟨ε / 2, hhalf_pos, ?_⟩
  intro p q hq hqN
  have hdist : ε / 2 ≤ dist x ((p : ℝ) / (q : ℝ)) := hhalf_in_S q hqN p
  have hhalf_nonneg : 0 ≤ ε / 2 := by linarith
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hq)
  have hqpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ τ := by
    exact one_le_rpow hqge1 hτ
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ τ := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hq
    exact rpow_pos_of_pos hqpos τ
  have hmul : ε / 2 ≤ (ε / 2) * (q : ℝ) ^ τ := by
    calc
      ε / 2 = (ε / 2) * 1 := by ring
      _ ≤ (ε / 2) * (q : ℝ) ^ τ := mul_le_mul_of_nonneg_left hqpow_ge1 hhalf_nonneg
  have hdiv_le : (ε / 2) / (q : ℝ) ^ τ ≤ ε / 2 := by
    exact (div_le_iff₀ hqpow_pos).2 hmul
  calc
    (ε / 2) / (q : ℝ) ^ τ ≤ ε / 2 := hdiv_le
    _ ≤ dist x ((p : ℝ) / (q : ℝ)) := hdist
    _ = |x - (p : ℝ) / (q : ℝ)| := by simpa [dist_eq]

/-- For nonrational `x` and nonnegative exponent `τ`, failure of
the fixed-exponent Diophantine lower bound implies `LiouvilleWith τ x`. -/
lemma liouvilleWith_of_not_hasDiophantineExponent
    {τ x : ℝ} (hτ : 0 ≤ τ)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (hnot : ¬ HasDiophantineExponent τ x) :
    LiouvilleWith τ x := by
  have hclose :
      ∀ c : ℝ, 0 < c →
        ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
          |x - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ τ :=
    (not_hasDiophantineExponent_iff
      (τ := τ) (x := x)).1 hnot
  refine ⟨1, ?_⟩
  refine Filter.frequently_atTop.2 ?_
  intro N
  rcases exists_pos_rational_error_bound_of_denom_le
      (τ := τ) (x := x) hτ hx_nonrat N with ⟨cN, hcN, hboundN⟩
  let c : ℝ := min (cN / 2) 1
  have hcN_half_pos : 0 < cN / 2 := by linarith
  have hc_pos : 0 < c := by
    exact lt_min hcN_half_pos zero_lt_one
  rcases hclose c hc_pos with ⟨p, q, hq, hlt⟩
  have hq_gt : N < q := by
    by_contra hq_not_gt
    have hq_le : q ≤ N := le_of_not_gt hq_not_gt
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ τ := by
      have hqposR : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast hq
      exact rpow_pos_of_pos hqposR τ
    have hq_lt_cN : c / (q : ℝ) ^ τ < cN / (q : ℝ) ^ τ := by
      have hc_lt_cN : c < cN := by
        have hc_le_half : c ≤ cN / 2 := min_le_left _ _
        have hc_half_lt : cN / 2 < cN := by linarith
        exact lt_of_le_of_lt hc_le_half hc_half_lt
      exact div_lt_div_of_pos_right hc_lt_cN hqpow_pos
    have hq_ge_cN : cN / (q : ℝ) ^ τ ≤ |x - (p : ℝ) / (q : ℝ)| :=
      hboundN p q hq hq_le
    have hq_ge_c : c / (q : ℝ) ^ τ ≤ |x - (p : ℝ) / (q : ℝ)| :=
      le_trans (le_of_lt hq_lt_cN) hq_ge_cN
    exact (not_lt_of_ge hq_ge_c) hlt
  have hqposR : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq
  have hqpow_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ τ := by
    exact le_of_lt (rpow_pos_of_pos hqposR τ)
  have hc_le_one : c ≤ 1 := min_le_right _ _
  have hlt_one : |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ τ := by
    have hdiv_le : c / (q : ℝ) ^ τ ≤ 1 / (q : ℝ) ^ τ :=
      div_le_div_of_nonneg_right hc_le_one hqpow_nonneg
    exact lt_of_lt_of_le hlt hdiv_le
  have hneq : x ≠ (p : ℝ) / (q : ℝ) := by
    intro hEq
    apply hx_nonrat
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    have hcast : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by
      norm_cast
    exact hcast.trans hEq.symm
  refine ⟨q, le_of_lt hq_gt, ?_⟩
  exact ⟨p, hneq, hlt_one⟩

/-- The complement of the fixed-exponent Diophantine set is
contained in the union of the embedded rationals and the fixed-exponent Liouville set
(for nonnegative exponent). -/
private lemma exponent_complement_subset_rat_or_liouvilleWith
    {τ : ℝ} (hτ : 0 ≤ τ) :
    {x : ℝ | ¬ HasDiophantineExponent τ x} ⊆
      Set.range ((↑) : ℚ → ℝ) ∪ {x : ℝ | LiouvilleWith τ x} := by
  intro x hx
  by_cases hxrat : x ∈ Set.range ((↑) : ℚ → ℝ)
  · exact Or.inl hxrat
  · exact Or.inr
      (liouvilleWith_of_not_hasDiophantineExponent
        (τ := τ) (x := x) hτ hxrat hx)

/-- For `τ > 2`, the complement of the fixed-exponent
Diophantine set has Lebesgue measure zero. -/
lemma volume_not_hasDiophantineExponent_eq_zero
    {τ : ℝ} (hτ : 2 < τ) :
    MeasureTheory.volume {x : ℝ | ¬ HasDiophantineExponent τ x} = 0 := by
  have hτ_nonneg : 0 ≤ τ := by linarith
  have hsubset :
      {x : ℝ | ¬ HasDiophantineExponent τ x} ⊆
        Set.range ((↑) : ℚ → ℝ) ∪ {x : ℝ | LiouvilleWith τ x} :=
    exponent_complement_subset_rat_or_liouvilleWith (τ := τ) hτ_nonneg
  have hRnull : MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ)) = 0 := by
    exact Set.Countable.measure_zero (Set.countable_range ((↑) : ℚ → ℝ)) MeasureTheory.volume
  have hLnull : MeasureTheory.volume {x : ℝ | LiouvilleWith τ x} = 0 := by
    exact volume_setOf_liouvilleWith_eq_zero (p := τ) hτ
  have hUnionNull :
      MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ) ∪ {x : ℝ | LiouvilleWith τ x}) = 0 := by
    rw [MeasureTheory.measure_union_null hRnull hLnull]
  exact MeasureTheory.measure_mono_null hsubset hUnionNull

/-- For a fixed exponent `τ > 2`, Lebesgue-almost every real number has a positive
constant `c` such that `|x - p/q| ≥ c / q^τ` for every integer numerator and positive
natural denominator. The set of exceptions has Lebesgue measure zero. -/
theorem fullMeasure_hasDiophantineExponent {τ : ℝ} (hτ : 2 < τ) :
    MeasureTheory.volume {x : ℝ | ¬ HasDiophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, HasDiophantineExponent τ x) :=
  let hnull := volume_not_hasDiophantineExponent_eq_zero hτ
  ⟨hnull, (ae_hasDiophantineExponent_iff MeasureTheory.volume).mpr hnull⟩

end Real
