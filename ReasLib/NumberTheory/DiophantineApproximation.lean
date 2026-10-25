/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
  exact MeasureTheory.measure_mono_null hsubset volume_iUnion_setOf_liouvilleWith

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

end Real
