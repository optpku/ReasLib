import Mathlib.Analysis.Real.Pi.Bounds
import ReasLib.Analysis.Real.Pi.Leibniz
import ReasLib.Analysis.Weierstrass
import Analysis2_Tao_2022.Chap04.section07_part1

section Chap04
section Section07

/-- Helper for Theorem 4.7.9: shifting by `firstPositiveSineZero / 2` converts
`Real.sin` to `Real.cos`. -/
lemma helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos (x : ℝ) :
    Real.sin (x + firstPositiveSineZero / 2) = Real.cos x := by
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  calc
    Real.sin (x + firstPositiveSineZero / 2)
        = Real.sin (x + Real.pi / 2) := by rw [hpi]
    _ = Real.cos x := Real.sin_add_pi_div_two x

/-- Helper for Theorem 4.7.9: division by `firstPositiveSineZero` after the
half-period shift simplifies to adding `1/2`. -/
lemma helperForTheorem_4_7_9_shifted_division_formula (x : ℝ) :
    (x + firstPositiveSineZero / 2) / firstPositiveSineZero =
      x / firstPositiveSineZero + (1 / 2 : ℝ) := by
  have hne : firstPositiveSineZero ≠ 0 :=
    helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero
  have hhalf : (firstPositiveSineZero / 2) / firstPositiveSineZero = (1 / 2 : ℝ) := by
    field_simp [hne]
  calc
    (x + firstPositiveSineZero / 2) / firstPositiveSineZero
        = x / firstPositiveSineZero + (firstPositiveSineZero / 2) / firstPositiveSineZero := by
          rw [add_div]
    _ = x / firstPositiveSineZero + (1 / 2 : ℝ) := by rw [hhalf]

/-- Helper for Theorem 4.7.9: integer-valuedness of the shifted quotient is
equivalent to half-integer-valuedness of the original quotient. -/
lemma helperForTheorem_4_7_9_exists_integer_shifted_iff_half_integer (x : ℝ) :
    (∃ n : ℤ, (x + firstPositiveSineZero / 2) / firstPositiveSineZero = (n : ℝ)) ↔
      (∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) + (1 / 2 : ℝ)) := by
  constructor
  · intro h
    rcases h with ⟨n, hn⟩
    have hshift : x / firstPositiveSineZero + (1 / 2 : ℝ) = (n : ℝ) := by
      calc
        x / firstPositiveSineZero + (1 / 2 : ℝ)
            = (x + firstPositiveSineZero / 2) / firstPositiveSineZero := by
              symm
              exact helperForTheorem_4_7_9_shifted_division_formula x
        _ = (n : ℝ) := hn
    have hx : x / firstPositiveSineZero = (n : ℝ) - (1 / 2 : ℝ) := by linarith
    have hcast_sub : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - (1 : ℝ) := by
      simpa using (Int.cast_sub n 1 : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - (1 : ℝ))
    refine ⟨n - 1, ?_⟩
    calc
      x / firstPositiveSineZero = (n : ℝ) - (1 / 2 : ℝ) := hx
      _ = ((n : ℝ) - (1 : ℝ)) + (1 / 2 : ℝ) := by ring
      _ = ((n - 1 : ℤ) : ℝ) + (1 / 2 : ℝ) := by rw [← hcast_sub]
  · intro h
    rcases h with ⟨n, hn⟩
    have hcast_add : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + (1 : ℝ) := by
      simpa using (Int.cast_add n 1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + (1 : ℝ))
    refine ⟨n + 1, ?_⟩
    calc
      (x + firstPositiveSineZero / 2) / firstPositiveSineZero
          = x / firstPositiveSineZero + (1 / 2 : ℝ) :=
            helperForTheorem_4_7_9_shifted_division_formula x
      _ = ((n : ℝ) + (1 / 2 : ℝ)) + (1 / 2 : ℝ) := by rw [hn]
      _ = (n : ℝ) + (1 : ℝ) := by ring
      _ = ((n + 1 : ℤ) : ℝ) := by rw [← hcast_add]

/-- Helper for Theorem 4.7.9: `Real.cos x = 0` is equivalent to vanishing of the
shifted sine value. -/
lemma helperForTheorem_4_7_9_cos_zero_iff_shifted_sin_zero (x : ℝ) :
    Real.cos x = 0 ↔ Real.sin (x + firstPositiveSineZero / 2) = 0 := by
  constructor
  · intro hcos
    rw [helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos x]
    exact hcos
  · intro hsin
    rw [← helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos x]
    exact hsin

/-- Theorem 4.7.9: For every real number `x` (with `π` given by Definition 4.7.2),
`Real.cos x = 0` if and only if `x / π` is an integer plus `(1/2)`. -/
theorem real_cos_eq_zero_iff_div_firstPositiveSineZero_half_integer (x : ℝ) :
    Real.cos x = 0 ↔ ∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) + (1 / 2 : ℝ) := by
  rw [helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    field_simp [Real.pi_ne_zero]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hx := (div_eq_iff Real.pi_ne_zero).mp hn
    rw [hx]
    ring

/- Helper for Proposition 4.7.11: the Leibniz series gives `π / 4` for
the conditional summation filter on `ℕ`. -/
#check (Real.hasSum_alternating_inv_odd_pi_div_four_conditional :
    HasSum (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) (Real.pi / 4)
      (SummationFilter.conditional ℕ))

/-- Helper for Proposition 4.7.11: the conditionally summed Leibniz identity
for `firstPositiveSineZero` (hence for `π`). -/
lemma firstPositiveSineZero_eq_four_mul_conditional_tsum_alternating_inv_odd :
    firstPositiveSineZero =
      4 * ∑'[SummationFilter.conditional ℕ] n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := by
  have htsum :
      (∑'[SummationFilter.conditional ℕ] n : ℕ,
        (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) = Real.pi / 4 :=
    Real.hasSum_alternating_inv_odd_pi_div_four_conditional.tsum_eq
  calc
    firstPositiveSineZero = Real.pi := helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
    _ = 4 * (Real.pi / 4) := by ring
    _ = 4 * ∑'[SummationFilter.conditional ℕ] n : ℕ,
      (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := by rw [htsum]

/- Helper for Proposition 4.7.11: the odd reciprocal series is not
unconditionally summable. -/
#check (Real.not_summable_inv_odd :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (2 * n + 1 : ℝ)))

/- Helper for Proposition 4.7.11: the alternating odd-reciprocal series is
not unconditionally summable. -/
#check (Real.not_summable_alternating_inv_odd :
    ¬ Summable (fun n : ℕ => (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))))

/-- Helper for Proposition 4.7.11: under Lean's default unconditional `tsum`,
the alternating odd-reciprocal series has value `0`. -/
lemma helperForProposition_4_7_11_tsum_alternating_inv_odd_eq_zero :
    (∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) = 0 := by
  exact tsum_eq_zero_of_not_summable
    Real.not_summable_alternating_inv_odd

/-- Helper for Proposition 4.7.11: consequently,
`4 * ∑' n, (-1)^n / (2n+1)` is `0` under unconditional `tsum`. -/
lemma helperForProposition_4_7_11_four_mul_tsum_alternating_inv_odd_eq_zero :
    4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) = 0 := by
  rw [helperForProposition_4_7_11_tsum_alternating_inv_odd_eq_zero]
  ring

/-- Helper for Proposition 4.7.11: the unconditional-series equality would
force `firstPositiveSineZero = 0`. -/
lemma firstPositiveSineZero_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd
    (hmain : firstPositiveSineZero =
      4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ))) :
    firstPositiveSineZero = 0 := by
  calc
    firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := hmain
    _ = 0 := helperForProposition_4_7_11_four_mul_tsum_alternating_inv_odd_eq_zero

/-- Helper for Proposition 4.7.11: lower bound `4 - 4/3 < firstPositiveSineZero`. -/
lemma helperForProposition_4_7_11_lower_bound :
    4 - 4 / 3 < firstPositiveSineZero := by
  have hleft : (4 - 4 / 3 : ℝ) < 3 := by norm_num
  have hright : (3 : ℝ) < firstPositiveSineZero := by
    calc
      (3 : ℝ) < Real.pi := Real.pi_gt_three
      _ = firstPositiveSineZero := by
        symm
        exact helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  exact lt_trans hleft hright

/-- Helper for Proposition 4.7.11: upper bound `firstPositiveSineZero < 4`. -/
lemma helperForProposition_4_7_11_upper_bound :
    firstPositiveSineZero < 4 := by
  calc
    firstPositiveSineZero = Real.pi := helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
    _ < 4 := Real.pi_lt_four

/-- Helper for Proposition 4.7.11: package the two stated numerical bounds
into a single conjunction. -/
lemma helperForProposition_4_7_11_bounds_conjunction :
    4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4 := by
  exact ⟨helperForProposition_4_7_11_lower_bound,
    helperForProposition_4_7_11_upper_bound⟩

/-- Helper for Proposition 4.7.11: under unconditional `tsum`, the asserted
Leibniz equality would force `firstPositiveSineZero = 0`, contradicting
`firstPositiveSineZero = Real.pi`. -/
lemma not_firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd :
    ¬ firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) := by
  intro hmain
  have hzero : firstPositiveSineZero = 0 :=
    firstPositiveSineZero_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd hmain
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  have hpi_zero : Real.pi = 0 := by
    calc
      Real.pi = firstPositiveSineZero := by symm; exact hpi
      _ = 0 := hzero
  exact Real.pi_ne_zero hpi_zero

/-- Helper for Proposition 4.7.11: the full conjunction in the target statement
is inconsistent with unconditional `tsum` for this series. -/
lemma helperForProposition_4_7_11_not_target_conjunction :
    ¬ (firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) ∧
      4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4) := by
  intro h
  exact
    not_firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd h.1

/-- Helper for Proposition 4.7.11: combining any witness of the main Leibniz
equality with the proven numerical bounds yields a contradiction under
unconditional `tsum`. -/
lemma helperForProposition_4_7_11_false_of_main_conjunct_and_bounds
    (hmain : firstPositiveSineZero =
      4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)))
    (hbounds : 4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4) : False := by
  have htarget :
      firstPositiveSineZero = 4 * ∑' n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) ∧
        4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4 :=
    ⟨hmain, hbounds⟩
  exact helperForProposition_4_7_11_not_target_conjunction htarget

/-- Proposition 4.7.11: the Leibniz series identity
`π = 4 * (1 - 1/3 + 1/5 - 1/7 + ⋯)` holds in Lean via the conditional
summation filter on `ℕ`; in particular, `4 - 4/3 < π < 4`. -/
theorem firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd_and_bounds :
    firstPositiveSineZero =
      4 * ∑'[SummationFilter.conditional ℕ] n : ℕ, (((-1 : ℝ) ^ n) / (2 * n + 1 : ℝ)) ∧
    4 - 4 / 3 < firstPositiveSineZero ∧ firstPositiveSineZero < 4 := by
  exact ⟨firstPositiveSineZero_eq_four_mul_conditional_tsum_alternating_inv_odd,
    helperForProposition_4_7_11_bounds_conjunction⟩

/-- The scaled cosine series is the canonical Weierstrass cosine series. -/
lemma scaledCosineSeriesFunction_eq_weierstrass :
    scaledCosineSeriesFunction = Weierstrass.function := by
  funext x
  simp only [scaledCosineSeriesFunction, Weierstrass.function, one_div,
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi]

/-- Helper for Proposition 4.7.12: each summand in the scaled cosine series is continuous. -/
lemma helperForProposition_4_7_12_termContinuous (n : ℕ) :
    Continuous (fun x : ℝ =>
      (1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)) := by
  simpa only [one_div, helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Weierstrass.continuous_term n

/-- Helper for Proposition 4.7.12: the geometric majorant `4^{-(n+1)}` is summable. -/
lemma helperForProposition_4_7_12_majorantSummable :
    Summable (fun n : ℕ => 1 / (4 : ℝ) ^ (n + 1)) := by
  have hgeomShift : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => (1 / 4 : ℝ) ^ n) 1).2
      (summable_geometric_of_lt_one (by positivity) (by norm_num))
  simpa [one_div_pow] using hgeomShift

/-- Helper for Proposition 4.7.12: each summand is bounded in norm by `4^{-(n+1)}`. -/
lemma helperForProposition_4_7_12_termNormBound (n : ℕ) (x : ℝ) :
    ‖(1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)‖ ≤
      1 / (4 : ℝ) ^ (n + 1) := by
  simpa only [one_div, inv_pow, helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Weierstrass.norm_term_le n x


/-- Helper for Proposition 4.7.12: partial sums converge uniformly to the infinite series. -/
lemma helperForProposition_4_7_12_uniformLimit_raw :
    TendstoUniformly
      (fun N => fun x =>
        Finset.sum (Finset.range N) (fun n =>
          (1 / (4 : ℝ) ^ (n + 1)) *
            Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)))
      scaledCosineSeriesFunction
      Filter.atTop := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass, Weierstrass.term, one_div,
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Weierstrass.tendstoUniformly_partialSums

/-- Helper for Proposition 4.7.12: each partial sum in the scaled cosine series is continuous. -/
lemma helperForProposition_4_7_12_partialSumsContinuous (N : ℕ) :
    Continuous (fun x : ℝ =>
      Finset.sum (Finset.range N) (fun n =>
        (1 / (4 : ℝ) ^ (n + 1)) *
          Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x))) := by
  exact continuous_finset_sum (Finset.range N)
    (fun n _ => helperForProposition_4_7_12_termContinuous n)

/-- Proposition 4.7.12: for `f(x) = ∑_{n=1}^∞ 4^{-n} cos(32^n π x)` (with
`π = firstPositiveSineZero` from Definition 4.7.2), the series converges uniformly
on `ℝ`; in particular, `f` is continuous on `ℝ`. -/
theorem scaledCosineSeries_uniformly_convergent_and_continuous :
    TendstoUniformly
      (fun N => fun x =>
        Finset.sum (Finset.range N) (fun n =>
          (1 / (4 : ℝ) ^ (n + 1)) *
            Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)))
      scaledCosineSeriesFunction Filter.atTop ∧
    Continuous scaledCosineSeriesFunction := by
  refine ⟨helperForProposition_4_7_12_uniformLimit_raw, ?_⟩
  rw [scaledCosineSeriesFunction_eq_weierstrass]
  exact Weierstrass.continuous

/-- Helper for Proposition 4.7.13: the `n`-th increment term of
`scaledCosineSeriesFunction` across mesh size `32^{-m}`. -/
noncomputable def helperForProposition_4_7_13_diffTerm (j : ℤ) (m n : ℕ) : ℝ :=
  ((1 / (4 : ℝ) ^ (n + 1)) *
      Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero *
        (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)))) -
    ((1 / (4 : ℝ) ^ (n + 1)) *
      Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero *
        ((j : ℝ) / ((32 : ℝ) ^ m))) )

/-- The source increment formula is the canonical mesh increment term. -/
lemma helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm (j : ℤ) (m n : ℕ) :
    helperForProposition_4_7_13_diffTerm j m n = Weierstrass.meshIncrementTerm j m n := by
  simp only [helperForProposition_4_7_13_diffTerm, Weierstrass.meshIncrementTerm,
    Weierstrass.term, one_div, helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi]


/-- Helper for Proposition 4.7.13: pointwise summability of the cosine series. -/
lemma helperForProposition_4_7_13_seriesSummableAtPoint (x : ℝ) :
    Summable (fun n : ℕ =>
      (1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)) := by
  simpa only [Weierstrass.term, one_div, helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Weierstrass.summable_term x

/- Helper for Proposition 4.7.13: for `n ≥ m`, the phase shift
`32^(n+1-m) * π` is an integer multiple of `2π`.
This proof fact is private in the shared Weierstrass owner. -/

/-- Helper for Proposition 4.7.13: all modes `n ≥ m` vanish in the increment. -/
lemma helperForProposition_4_7_13_highModesVanish
    (j : ℤ) (m n : ℕ) (hnm : m ≤ n) :
    helperForProposition_4_7_13_diffTerm j m n = 0 := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.meshIncrementTerm_eq_zero_of_le j m n hnm

/-- Helper for Proposition 4.7.13: the increment equals a finite sum over modes `< m`. -/
lemma helperForProposition_4_7_13_increment_asFiniteSum
    (j : ℤ) (m : ℕ) :
    scaledCosineSeriesFunction (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        scaledCosineSeriesFunction ((j : ℝ) / ((32 : ℝ) ^ m)) =
      ∑ n ∈ Finset.range m, helperForProposition_4_7_13_diffTerm j m n := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.function_sub_eq_sum_meshIncrementTerm j m

/-- Helper for Proposition 4.7.13: the main mode `n = m-1` contributes exactly
`2 / 4^m` in absolute value. -/
lemma helperForProposition_4_7_13_mainMode_exact
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |helperForProposition_4_7_13_diffTerm j m (m - 1)| = 2 / (4 : ℝ) ^ m := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.abs_meshIncrementTerm_main j m hm

/- Helper for Proposition 4.7.13: finite geometric bound for
`∑_{n < m-1} 8^{n+1}`.
This proof fact is private in the shared Weierstrass owner. -/

/-- Helper for Proposition 4.7.13: each increment mode is bounded by a
Lipschitz estimate for cosine. -/
lemma helperForProposition_4_7_13_singleLowMode_absBound
    (j : ℤ) (m n : ℕ) :
    |helperForProposition_4_7_13_diffTerm j m n| ≤
      (Real.pi / (32 : ℝ) ^ m) * (8 : ℝ) ^ (n + 1) := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.abs_meshIncrementTerm_le j m n

/- Helper for Proposition 4.7.13: the finite sum of absolute low-mode terms is
bounded by the corresponding geometric series.
This proof fact is private in the shared Weierstrass owner. -/

/- Helper for Proposition 4.7.13: the geometric-factor estimate implies the
final `1 / 4^m` bound.
This proof fact is private in the shared Weierstrass owner. -/

/-- Helper for Proposition 4.7.13: the sum of low modes `n < m-1` is bounded by
`1 / 4^m` in absolute value. -/
lemma helperForProposition_4_7_13_lowModes_bound
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |∑ n ∈ Finset.range (m - 1), helperForProposition_4_7_13_diffTerm j m n| ≤
      1 / (4 : ℝ) ^ m := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.abs_sum_meshIncrementTerm_low_le j m hm

/- Helper for Proposition 4.7.13: if the main term has size `2/4^m` and the
error is bounded by `1/4^m`, then the total has size at least `1/4^m`.
This proof fact is private in the shared Weierstrass owner. -/

/-- Proposition 4.7.13: for every `j : ℤ` and every integer `m ≥ 1`,
for `f(x) = ∑_{n=1}^∞ 4^{-n} cos(32^n π x)` (with `π = firstPositiveSineZero`),
the increment across consecutive points of mesh size `32^{-m}` satisfies
`|f((j+1)/32^m) - f(j/32^m)| ≥ 4^{-m}`. -/
theorem scaledCosineSeries_increment_lower_bound
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |scaledCosineSeriesFunction (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        scaledCosineSeriesFunction ((j : ℝ) / ((32 : ℝ) ^ m))| ≥
      (1 / ((4 : ℝ) ^ m)) := by
  simpa only [scaledCosineSeriesFunction_eq_weierstrass,
    helperForProposition_4_7_13_diffTerm_eq_meshIncrementTerm] using
    Weierstrass.mesh_increment_lower_bound j m hm


end Section07
end Chap04
