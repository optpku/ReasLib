/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.PeriodicTent
public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Mixture
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# A probability law on the odd integers

The law `oddSquarePMF` assigns mass `4 / (π² k²)` to each odd integer
`k`. Its characteristic function is the `2π`-periodic tent function.
The file also computes singleton masses for the equally weighted mixture
of a point mass at zero and the law obtained by doubling an odd-square
variable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory

noncomputable section

/-- A real number is an odd integer if it is the cast of an odd element of `ℤ`. -/
@[expose]
def Real.IsOddInteger (x : ℝ) : Prop :=
  ∃ k : ℤ, Odd k ∧ x = (k : ℝ)

namespace ProbabilityTheory

/-- The odd positive masses `4 / (π² n²)` sum to `1 / 2`. -/
private theorem oddNatSquareMassReal_hasSum :
    HasSum (fun n : ℕ => if Odd n then 4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) else 0) (1 / 2 : ℝ) := by
  -- Route correction: instead of splitting the Basel series into even and odd tails directly,
  -- compare the cosine series at `x = 0` and `x = 1 / 2`; their difference isolates the odd
  -- coefficients in one step.
  have hzero :
      HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * (0 : ℝ)))
        (Real.pi ^ 2 * (0 ^ 2 - 0 + 1 / 6)) :=
    Real.hasSum_cos_div_sq (x := 0) (by simp)
  have hhalf :
      HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * (1 / 2 : ℝ)))
        (Real.pi ^ 2 * ((1 / 2 : ℝ) ^ 2 - 1 / 2 + 1 / 6)) :=
    Real.hasSum_cos_div_sq (x := 1 / 2) (by constructor <;> norm_num)
  convert (hzero.sub hhalf).mul_left (2 / Real.pi ^ 2) using 1 <;> try rfl
  · funext n
    by_cases hn : Odd n
    · -- Proof comment: on odd indices the cosine difference is `1 - (-1) = 2`.
      have hcos0 : Real.cos (2 * Real.pi * n * (0 : ℝ)) = 1 := by simp
      have hcos : Real.cos (2 * Real.pi * n * (1 / 2 : ℝ)) = -1 := by
        calc
          Real.cos (2 * Real.pi * n * (1 / 2 : ℝ)) = Real.cos (n * Real.pi) := by ring_nf
          _ = (-1 : ℝ) ^ n := Real.cos_nat_mul_pi n
          _ = -1 := hn.neg_one_pow
      have hnz : (n : ℝ) ≠ 0 := by
        intro hn0
        have : n = 0 := by exact_mod_cast hn0
        simp [this] at hn
      have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hnz
      rw [ite_eq_left hn, hcos0, hcos]
      field_simp [Real.pi_ne_zero, hn0]
      ring
    · -- Proof comment: on even indices the cosine difference is `1 - 1 = 0`.
      have hcos0 : Real.cos (2 * Real.pi * n * (0 : ℝ)) = 1 := by simp
      have hcos : Real.cos (2 * Real.pi * n * (1 / 2 : ℝ)) = 1 := by
        have hEven : Even n := Nat.not_odd_iff_even.mp hn
        calc
          Real.cos (2 * Real.pi * n * (1 / 2 : ℝ)) = Real.cos (n * Real.pi) := by ring_nf
          _ = (-1 : ℝ) ^ n := Real.cos_nat_mul_pi n
          _ = 1 := hEven.neg_one_pow
      rw [ite_eq_right hn, hcos0, hcos]
      ring
  · -- Proof comment: the two Bernoulli evaluations differ by exactly `π² / 4`.
    norm_num
    field_simp [Real.pi_ne_zero]
    ring

/-- The real odd-square coefficients on `ℤ` sum to `1`. -/
private theorem oddSquareMassReal_hasSum :
    HasSum (fun x : ℤ => if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0) 1 := by
  -- Proof comment: the coefficient function is even on `ℤ`, so the positive and negative
  -- branches contribute the same sum and the value at `0` vanishes.
  let f : ℤ → ℝ := fun x ↦ if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0
  have hnat : HasSum (fun n : ℕ ↦ f n) (1 / 2 : ℝ) := by
    simpa [f] using oddNatSquareMassReal_hasSum
  have hneg : HasSum (fun n : ℕ ↦ f (-n)) (1 / 2 : ℝ) := by
    -- Proof comment: negating an integer preserves oddness and the square in the denominator.
    convert oddNatSquareMassReal_hasSum using 1
    ext n
    simp [f, odd_neg]
  have hf0 : f 0 = 0 := by simp [f]
  have hsum : HasSum f ((1 / 2 : ℝ) + 1 / 2 - f 0) := HasSum.of_nat_of_neg hnat hneg
  have hsum' : HasSum f 1 := by
    convert hsum using 0
    norm_num [hf0]
  simpa [f] using hsum'

/-- The explicit odd-square masses are nonnegative. -/
private theorem oddSquareMassReal_nonneg (x : ℤ) :
    0 ≤ if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0 := by
  -- Proof comment: an odd integer is nonzero, so the denominator is a positive square.
  by_cases hx : Odd x
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hsq : 0 < (x : ℝ) ^ 2 := by
      exact sq_pos_of_ne_zero (by exact_mod_cast hx0)
    rw [ite_eq_left hx]
    exact div_nonneg (by positivity) (le_of_lt (mul_pos (sq_pos_of_ne_zero Real.pi_ne_zero) hsq))
  · simp [hx]

-- Proof sketch: split the series over odd and even integers, rewrite the odd part as the classical
-- Basel-type sum over `(2n + 1)⁻²`, and use `∑' n, 8 / (π^2 * (2n + 1)^2) = 1`.
private theorem oddSquarePMF_hasSum :
    HasSum (fun x : ℤ ↦ ENNReal.ofReal
      (if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0)) 1 := by
  -- Proof comment: the real normalization transfers to `ENNReal` because every mass is
  -- nonnegative.
  apply ENNReal.hasSum_coe.mpr
  rw [← Real.toNNReal_one]
  exact oddSquareMassReal_hasSum.toNNReal oddSquareMassReal_nonneg

/-- The probability mass function on `ℤ` whose odd masses are proportional to `x⁻²` and whose
even masses vanish. -/
@[expose]
def oddSquarePMF : PMF ℤ :=
  ⟨fun x ↦ ENNReal.ofReal
      (if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0),
    by exact oddSquarePMF_hasSum⟩

-- Proof sketch: unfold `oddSquarePMF`; the singleton masses are definitionally
-- the odd-square formula used to build the PMF.
/-- The masses of `oddSquarePMF` are `4 / (π^2 x^2)` on odd integers and `0` on even integers. -/
theorem oddSquarePMF_apply (x : ℤ) :
    oddSquarePMF x = ENNReal.ofReal (if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0) := rfl

/-- The real masses of `oddSquarePMF` are the odd-square coefficients. -/
theorem oddSquarePMF_toReal_apply (x : ℤ) :
    (oddSquarePMF x).toReal = if Odd x then 4 / (Real.pi ^ 2 * (x : ℝ) ^ 2) else 0 := by
  -- Proof comment: `oddSquarePMF` was defined from the explicit odd-square masses, so only the
  -- nonnegativity needed for `ENNReal.toReal_ofReal` remains.
  rw [oddSquarePMF_apply]
  exact ENNReal.toReal_ofReal (oddSquareMassReal_nonneg x)

/-- The odd-square coefficients are symmetric under `x ↦ -x`. -/
private theorem oddSquarePMF_toReal_neg (x : ℤ) :
    (oddSquarePMF (-x)).toReal = (oddSquarePMF x).toReal := by
  -- Proof comment: oddness is invariant under negation, and the coefficient only depends on the
  -- square of the integer.
  rw [oddSquarePMF_toReal_apply, oddSquarePMF_toReal_apply]
  by_cases hx : Odd x
  · simp [hx, odd_neg]
  · simp [hx, odd_neg]

/-- The pushed-forward odd-square PMF has the expected Fourier series
expansion. -/
private theorem charFun_oddSquarePMF_eq_tsum (t : ℝ) :
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t =
      ∑' n : ℤ, (((oddSquarePMF n).toReal : ℂ) * Complex.exp ((t * (n : ℝ)) * Complex.I)) := by
  -- Proof comment: first pull the real-valued characteristic-function integral back through the
  -- map `ℤ → ℝ`, then expand the discrete `PMF` integral as a `tsum` of singleton masses.
  rw [MeasureTheory.charFun_apply_real]
  rw [integral_map ((measurable_of_countable ((↑) : ℤ → ℝ)).aemeasurable) (by fun_prop)]
  have hInt :
      Integrable (fun n : ℤ ↦ Complex.exp ((t * (n : ℝ)) * Complex.I)) oddSquarePMF.toMeasure := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards with n
    simpa using
      (show ‖Complex.exp (((t * (n : ℝ)) : ℝ) * Complex.I)‖ ≤ (1 : ℝ) from
        le_of_eq (Complex.norm_exp_ofReal_mul_I (t * (n : ℝ))))
  simpa [Measure.real, Complex.real_smul] using
    (PMF.integral_eq_tsum oddSquarePMF
      (fun n : ℤ ↦ Complex.exp ((t * (n : ℝ)) * Complex.I)) hInt)

/-- The odd-square characteristic function is `2π`-periodic. -/
private theorem charFun_oddSquarePMF_periodic :
    Function.Periodic
      (fun t ↦ charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t)
      (2 * Real.pi) := by
  -- Proof comment: after expanding the characteristic function as an integer Fourier series, the
  -- shift by `2π` contributes the factor `exp (n * 2π i) = 1` to each summand.
  intro t
  change charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) (t + 2 * Real.pi) =
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t
  rw [charFun_oddSquarePMF_eq_tsum, charFun_oddSquarePMF_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hexp :
      Complex.exp (↑(t + 2 * Real.pi) * (n : ℂ) * Complex.I) =
        Complex.exp (↑t * (n : ℂ) * Complex.I) := by
    calc
      Complex.exp (↑(t + 2 * Real.pi) * (n : ℂ) * Complex.I) =
          Complex.exp (↑t * (n : ℂ) * Complex.I + ((n : ℤ) * (2 * Real.pi * Complex.I))) := by
            congr 1
            calc
              ↑(t + 2 * Real.pi) * (n : ℂ) * Complex.I =
                  (↑t + 2 * ↑Real.pi) * (n : ℂ) * Complex.I := by norm_num
              _ = ↑t * (n : ℂ) * Complex.I + 2 * ↑Real.pi * (n : ℂ) * Complex.I := by ring
              _ = ↑t * (n : ℂ) * Complex.I + ((n : ℤ) * (2 * Real.pi * Complex.I)) := by ring
      _ = Complex.exp (↑t * (n : ℂ) * Complex.I) *
          Complex.exp ((n : ℤ) * (2 * Real.pi * Complex.I)) := by
            rw [Complex.exp_add]
      _ = Complex.exp (↑t * (n : ℂ) * Complex.I) := by
            rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa using congrArg (fun z ↦ (((oddSquarePMF n).toReal : ℂ) * z)) hexp

/-- Pairing the `n` and `-n` Fourier terms produces one cosine
coefficient. -/
private theorem oddSquareFourierPair_eq_cos (t : ℝ) (n : ℕ) :
    (((oddSquarePMF n).toReal : ℂ) * Complex.exp ((t * (n : ℝ)) * Complex.I) +
        (((oddSquarePMF (-n)).toReal : ℂ) * Complex.exp ((t * (-(n : ℤ) : ℝ)) * Complex.I))) =
      (((if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else 0 : ℝ)) :
        ℂ) := by
  -- Proof comment: the masses are symmetric under `n ↦ -n`, so the exponential pair collapses to
  -- the standard `2 cos` expression.
  rw [oddSquarePMF_toReal_neg (x := (n : ℤ))]
  have hpair :
      Complex.exp ((t * (n : ℝ)) * Complex.I) +
          Complex.exp ((t * (-(n : ℤ) : ℝ)) * Complex.I) =
        (((2 * Real.cos ((n : ℝ) * t) : ℝ)) : ℂ) := by
    have hfirst : (t * (n : ℝ)) * Complex.I = ((n : ℝ) * t) * Complex.I := by ring
    have hsecond : (t * (-(n : ℤ) : ℝ)) * Complex.I = -((t * (n : ℝ)) * Complex.I) := by
      calc
        (t * (-(n : ℤ) : ℝ)) * Complex.I = (t * (-(n : ℝ))) * Complex.I := by norm_num
        _ = (-(t * (n : ℝ))) * Complex.I := by ring
        _ = -((t * (n : ℝ)) * Complex.I) := by ring
    have hnegfirst : -((t * (n : ℝ)) * Complex.I) = -(((n : ℝ) * t) * Complex.I) := by
      rw [hfirst]
    have hnegmul : -(((n : ℝ) * t) * Complex.I) = (-((n : ℝ) * t)) * Complex.I := by
      ring
    calc
      Complex.exp ((t * (n : ℝ)) * Complex.I) + Complex.exp ((t * (-(n : ℤ) : ℝ)) * Complex.I) =
          Complex.exp (((n : ℝ) * t) * Complex.I) + Complex.exp ((-((n : ℝ) * t)) * Complex.I) := by
            rw [hfirst, hsecond, hnegfirst, hnegmul]
      _ = 2 * Complex.cos ((n : ℝ) * t) := (Complex.two_cos ((n : ℝ) * t)).symm
      _ = (((2 * Real.cos ((n : ℝ) * t) : ℝ)) : ℂ) := by
            simp [Complex.ofReal_cos]
  by_cases hn : Odd n
  · have hcoeff :
        ((oddSquarePMF n).toReal : ℂ) =
          (((4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ)) : ℂ) := by
        simp [oddSquarePMF_toReal_apply, hn]
    rw [hcoeff]
    calc
      (((4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ)) : ℂ) * Complex.exp ((t * (n : ℝ)) * Complex.I) +
          (((4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ)) : ℂ) *
            Complex.exp ((t * (-(n : ℤ) : ℝ)) * Complex.I) =
        (((4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ)) : ℂ) *
          (Complex.exp ((t * (n : ℝ)) * Complex.I) +
            Complex.exp ((t * (-(n : ℤ) : ℝ)) * Complex.I)) := by
          ring
      _ =
          (((4 / (Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ)) : ℂ) *
            ((((2 * Real.cos ((n : ℝ) * t) : ℝ)) : ℂ)) := by
          rw [hpair]
      _ = (((8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) : ℝ)) : ℂ) := by
          simp
          ring
      _ = (((if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else
            0 : ℝ)) : ℂ) := by
          simp [hn]
  · have hcoeff : ((oddSquarePMF n).toReal : ℂ) = 0 := by
      simp [oddSquarePMF_toReal_apply, hn]
    rw [hcoeff]
    simp [hn]

/-- The odd-square characteristic function equals the odd cosine
series. -/
private theorem charFun_oddSquarePMF_eq_cosineSeries (t : ℝ) :
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t =
      (((∑' n : ℕ, if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else
          0 : ℝ)) : ℂ) := by
  -- Route correction: normalize the symmetric `ℤ`-indexed exponential series first, so the
  -- closing argument can use the real cosine series API directly.
  let f : ℤ → ℂ := fun n ↦
    (((oddSquarePMF n).toReal : ℂ) * Complex.exp ((t * (n : ℝ)) * Complex.I))
  have hcoeff :
      Summable (fun n : ℤ ↦ (oddSquarePMF n).toReal) := by
    simpa [oddSquarePMF_toReal_apply] using oddSquareMassReal_hasSum.summable
  have hf : Summable f := by
    refine Summable.of_norm_bounded hcoeff ?_
    intro n
    have hnonneg : 0 ≤ (oddSquarePMF n).toReal := by
      simpa [oddSquarePMF_toReal_apply] using oddSquareMassReal_nonneg n
    dsimp [f]
    have hexp : ‖Complex.exp (↑t * ↑n * Complex.I)‖ = 1 := by
      simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (t * (n : ℝ))
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp [abs_of_nonneg hnonneg]
  have hzero : f 0 = 0 := by
    simp [f, oddSquarePMF_toReal_apply]
  rw [charFun_oddSquarePMF_eq_tsum]
  calc
    ∑' n : ℤ, (((oddSquarePMF n).toReal : ℂ) * Complex.exp ((t * (n : ℝ)) * Complex.I)) =
        ∑' n : ℕ, (f n + f (-n)) := by
          have htsum := tsum_nat_add_neg hf
          rw [hzero, add_zero] at htsum
          simpa [f] using htsum.symm
    _ = ∑' n : ℕ, (((if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else
          0 : ℝ)) : ℂ) := by
          refine tsum_congr fun n ↦ ?_
          simpa [f] using oddSquareFourierPair_eq_cos t n
    _ = (((∑' n : ℕ, if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else
          0 : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_tsum]

/-- On `[-π, π)`, the odd-square characteristic function collapses to the
affine tent formula. -/
private theorem charFun_oddSquarePMF_eq_of_mem_Ico {t : ℝ}
    (ht : t ∈ Set.Ico (-Real.pi) Real.pi) :
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t =
      (1 - 2 * |t| / Real.pi : ℂ) := by
  -- Proof comment: the new bridge lemma puts the characteristic function into the same odd cosine
  -- normal form as the real tent-series computation.
  simpa [Real.oddCosineSeries_eq_tent_of_mem_Ico ht] using
    charFun_oddSquarePMF_eq_cosineSeries t

-- Proof sketch: apply the discrete Fourier inversion formula on `ℤ` to the periodic tent function,
-- compute the singleton masses by partial integration, and identify the resulting probability law
-- with the pushforward of `oddSquarePMF.toMeasure` along `ℤ → ℝ`.
/-- The `2π`-periodic tent function is the characteristic function of the
probability measure on `ℤ` with masses `4 / (π^2 x^2)` on odd integers and `0` on even integers. -/
theorem charFun_oddSquarePMF (t : ℝ) :
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) t =
      (Real.periodicTent t : ℂ) := by
  -- Proof comment: write `t` as its `[-π, π)` representative plus an integral multiple of `2π`,
  -- then apply the fundamental-domain identity and transport it back by periodicity.
  set u : ℝ := toIcoMod Real.two_pi_pos (-Real.pi) t with hu_def
  have hu' : u ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    simpa [hu_def] using toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) t
  have hu : u ∈ Set.Ico (-Real.pi) Real.pi := by
    refine ⟨hu'.1, ?_⟩
    have hupper : u < -Real.pi + 2 * Real.pi := hu'.2
    linarith
  rcases ((toIcoMod_eq_iff Real.two_pi_pos).1 hu_def.symm) with ⟨_, ⟨z, hz⟩⟩
  rw [hz]
  calc
    charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) (u + z • (2 * Real.pi)) =
        charFun (oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)) u := by
          simpa using (charFun_oddSquarePMF_periodic.zsmul z) u
    _ = (1 - 2 * |u| / Real.pi : ℂ) := charFun_oddSquarePMF_eq_of_mem_Ico hu
    _ = (Real.periodicTent u : ℂ) := by
          norm_num [Real.periodicTent_eq_of_mem_Ico hu]
    _ = (Real.periodicTent (u + z • (2 * Real.pi)) : ℂ) := by
          symm
          simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) ((Real.periodicTent_periodic.zsmul z) u)

/-- The pushforward of the odd-square law by the integer cast into `ℝ`. -/
private abbrev oddSquareRealMeasure : Measure ℝ :=
  oddSquarePMF.toMeasure.map fun x : ℤ ↦ (x : ℝ)

/-- Oddness of an integer cast to `ℝ` is exactly oddness of the original
integer. -/
private theorem isOddInteger_intCast_iff (k : ℤ) :
    Real.IsOddInteger (k : ℝ) ↔ Odd k := by
  constructor
  · rintro ⟨m, hmOdd, hm⟩
    have hmk : m = k := Int.cast_injective (α := ℝ) hm.symm
    simpa [hmk] using hmOdd
  · intro hkOdd
    exact ⟨k, hkOdd, rfl⟩

/-- The singleton `{(k : ℝ)}` pulls back through the cast `ℤ → ℝ` to
the singleton `{k}`. -/
private theorem intCast_preimage_singleton (k : ℤ) :
    (fun z : ℤ ↦ (z : ℝ)) ⁻¹' ({(k : ℝ)} : Set ℝ) = {k} := by
  -- Proof comment: integer casts into `ℝ` are injective, so only the original integer lands in
  -- the target singleton.
  ext z
  simp [Int.cast_injective.eq_iff]

open Classical in
/-- The integer-cast pushforward of the odd-square law has real singleton mass
`4 / (π² y²)` at odd integers and zero elsewhere. -/
private theorem oddSquareRealMeasure_real_singleton (y : ℝ) :
    oddSquareRealMeasure.real ({y} : Set ℝ) = if Real.IsOddInteger y then 4 / (Real.pi ^ 2 * y ^ 2) else 0 := by
  by_cases hyInt : ∃ k : ℤ, y = k
  · rcases hyInt with ⟨k, rfl⟩
    -- Pull the singleton back to the integers and evaluate its real PMF mass.
    rw [Measure.real_def, oddSquareRealMeasure]
    rw [Measure.map_apply (measurable_of_countable ((↑) : ℤ → ℝ))
      (measurableSet_singleton (k : ℝ)), intCast_preimage_singleton]
    rw [oddSquarePMF.toMeasure_apply_singleton k (measurableSet_singleton k),
      oddSquarePMF_toReal_apply]
    simp [isOddInteger_intCast_iff]
  · -- Proof comment: if `y` is not an integer, its singleton has empty preimage under the cast
    -- map, so the pushed-forward measure assigns it mass `0`.
    have hpreimage :
        (fun z : ℤ ↦ (z : ℝ)) ⁻¹' ({y} : Set ℝ) = (∅ : Set ℤ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      constructor
      · intro hz
        exact (hyInt ⟨z, hz.symm⟩).elim
      · intro hz
        exact hz.elim
    rw [Measure.real_def, oddSquareRealMeasure]
    rw [Measure.map_apply (measurable_of_countable ((↑) : ℤ → ℝ)) (measurableSet_singleton y)]
    rw [hpreimage]
    have hnotOdd : ¬ Real.IsOddInteger y := by
      rintro ⟨k, _, hk⟩
      exact hyInt ⟨k, hk⟩
    simp [hnotOdd]

/-- The singleton `{x}` pulls back through the doubling map to
`{x / 2}`. -/
private theorem double_preimage_singleton (x : ℝ) :
    (fun y : ℝ ↦ (2 : ℝ) * y) ⁻¹' ({x} : Set ℝ) = {x / 2} := by
  -- Proof comment: solving `2 * y = x` over `ℝ` gives the unique solution `y = x / 2`.
  ext y
  simp [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

open Classical in
/-- The doubled odd-square measure has singleton mass at `x` equal to the original
odd-square mass at `x / 2`. -/
private theorem oddSquareDoubleMap_real_singleton (x : ℝ) :
    (oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y)).real ({x} : Set ℝ) =
      if Real.IsOddInteger (x / 2) then 4 / (Real.pi ^ 2 * (x / 2) ^ 2) else 0 := by
  -- Proof comment: rewrite the doubled singleton as the preimage singleton `{x / 2}` and reuse
  -- the already computed masses for the integer-cast pushforward.
  rw [Measure.real_def]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x), double_preimage_singleton]
  simpa [Measure.real_def] using oddSquareRealMeasure_real_singleton (x / 2)

open Classical in
/-- For the integer-cast pushforward `μ` of the odd-square law, the measure
`ν = 1/2 δ_0 + 1/2 (x ↦ 2x)_* μ` satisfies `ν({0}) = 1/2`, `ν({x}) = 8 / (π^2 x^2)` when
`x / 2` is an odd integer, and `ν({x}) = 0` otherwise. -/
theorem oddSquare_halfDiracAddDilation_real_singleton (x : ℝ) :
    (Measure.halfDiracAddDilation
      (oddSquarePMF.toMeasure.map fun z : ℤ ↦ (z : ℝ))).real ({x} : Set ℝ) =
      if x = 0 then
        1 / 2
      else if Real.IsOddInteger (x / 2) then
        8 / (Real.pi ^ 2 * x ^ 2)
      else
        0 := by
  -- Proof comment: expand the measure on the singleton `{x}`, then evaluate the doubled
  -- pushforward mass using the transport lemma above.
  rw [Measure.halfDiracAddDilation]
  have hsmulDirac : (((1 / 2 : ENNReal) • Measure.dirac 0) ({x} : Set ℝ)) ≠ ⊤ := by
    simpa [Measure.smul_apply] using
      ENNReal.mul_ne_top (by simp : (1 / 2 : ENNReal) ≠ ⊤)
        (measure_ne_top (Measure.dirac 0) ({x} : Set ℝ))
  have hsmulMap : (((1 / 2 : ENNReal) • oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y)) ({x} : Set ℝ)) ≠ ⊤ := by
    simpa [Measure.smul_apply] using
      ENNReal.mul_ne_top (by simp : (1 / 2 : ENNReal) ≠ ⊤)
        (measure_ne_top (oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y)) ({x} : Set ℝ))
  have hAdd :
      (((1 / 2 : ENNReal) • Measure.dirac 0 +
          (1 / 2 : ENNReal) • oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y)).real ({x} : Set ℝ)) =
        (((1 / 2 : ENNReal) • Measure.dirac 0).real ({x} : Set ℝ)) +
          (((1 / 2 : ENNReal) • oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y)).real ({x} : Set ℝ)) :=
    MeasureTheory.measureReal_add_apply (μ₁ := ((1 / 2 : ENNReal) • Measure.dirac 0))
      (μ₂ := ((1 / 2 : ENNReal) • oddSquareRealMeasure.map (fun y ↦ (2 : ℝ) * y))) (s := ({x} : Set ℝ))
      hsmulDirac hsmulMap
  rw [hAdd, MeasureTheory.measureReal_ennreal_smul_apply,
    MeasureTheory.measureReal_ennreal_smul_apply]
  rw [oddSquareDoubleMap_real_singleton]
  by_cases hx : x = 0
  · -- Proof comment: the Dirac part contributes all of the mass at `0`, and the doubled
    -- odd-square law contributes none because `0` is not an odd integer.
    subst x
    have hzero : ¬ Real.IsOddInteger (0 : ℝ) := by
      simpa using (isOddInteger_intCast_iff 0).not.mpr (by simp)
    simp [Measure.real_def, hzero]
  · -- Proof comment: away from `0`, the Dirac contribution vanishes, so only the doubled odd
    -- atom remains.
    rw [ite_eq_right hx]
    have hDiracZero : (Measure.dirac 0 : Measure ℝ).real ({x} : Set ℝ) = 0 := by
      simp [Measure.real_def, Ne.symm hx]
    rw [hDiracZero, mul_zero, zero_add]
    by_cases hOdd : Real.IsOddInteger (x / 2)
    · simp only [ite_eq_left hOdd, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      have hx2 : x / 2 ≠ 0 := by
        exact div_ne_zero hx (by norm_num)
      -- Proof comment: simplify the rescaled denominator `(x / 2)^2` to recover the textbook
      -- coefficient `8 / (π^2 x^2)`.
      field_simp [hx, hx2, Real.pi_ne_zero]
      ring
    · simp [hOdd]

end ProbabilityTheory
