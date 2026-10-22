module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Set Filter

/-- A real function satisfies the normalized logarithm laws on positive arguments:
its derivative is the reciprocal, it is strictly increasing and surjective there,
has the logarithmic endpoint limits, and respects products and rational powers. -/
def LogAxioms (L : ℝ → ℝ) : Prop :=
  L 1 = 0 ∧
    (∀ x > 0, HasDerivAt L (1 / x) x) ∧
    StrictMonoOn L (Set.Ioi 0) ∧
    Function.Surjective (fun x : Set.Ioi (0 : ℝ) => L x) ∧
    Tendsto L (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    Tendsto L atTop atTop ∧
    (∀ {x y}, 0 < x → 0 < y → L (x * y) = L x + L y) ∧
    (∀ {q : ℚ} {x}, 0 < x → L (Real.rpow x q) = (q : ℝ) * L x)

/-- The real logarithm satisfies the normalized logarithm laws on positive arguments. -/
lemma log_satisfies_LogAxioms : LogAxioms Real.log := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    simpa [one_div] using (Real.hasDerivAt_log hx')
  · simpa using Real.strictMonoOn_log
  · intro y
    refine ⟨⟨Real.exp y, Real.exp_pos y⟩, ?_⟩
    simp
  · simpa using Real.tendsto_log_nhdsGT_zero
  · simpa using Real.tendsto_log_atTop
  · intro x y hx hy
    simpa using (Real.log_mul (ne_of_gt hx) (ne_of_gt hy))
  · intro q x hx
    simpa using (Real.log_rpow (x := x) (y := (q : ℝ)) hx)

/-- A function satisfying the logarithm laws agrees with the real logarithm at every positive argument. -/
lemma logAxioms_eq_log_on_pos {L : ℝ → ℝ} (hL : LogAxioms L) {x : ℝ} (hx : 0 < x) :
    L x = Real.log x := by
  rcases hL with ⟨hL1, hderiv, -, -, -, -, -, -⟩
  have hypos_of_mem : ∀ y ∈ Set.uIcc (1 : ℝ) x, 0 < y := by
    intro y hy
    rcases le_total 1 x with hle | hge
    · have hy' : y ∈ Set.Icc (1 : ℝ) x := by
        simpa [Set.uIcc_of_le hle] using hy
      exact lt_of_lt_of_le zero_lt_one hy'.1
    · have hy' : y ∈ Set.Icc x 1 := by
        simpa [Set.uIcc_of_ge hge] using hy
      exact lt_of_lt_of_le hx hy'.1
  have hderiv' : ∀ y ∈ Set.uIcc (1 : ℝ) x, HasDerivAt L (1 / y) y := by
    intro y hy
    exact hderiv y (hypos_of_mem y hy)
  have hne : ∀ y : ℝ, y ∈ Set.uIcc (1 : ℝ) x → y ≠ 0 := by
    intro y hy
    exact ne_of_gt (hypos_of_mem y hy)
  have hint :
      IntervalIntegrable (fun y : ℝ => 1 / y) MeasureTheory.volume (1 : ℝ) x := by
    simpa using
      (intervalIntegral.intervalIntegrable_one_div (μ := MeasureTheory.volume) (a := (1 : ℝ))
        (b := x) (f := fun y => y) hne continuousOn_id)
  have hInt : ∫ y in (1 : ℝ)..x, (1 / y) = L x - L 1 := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := x) (f := L)
        (f' := fun y => 1 / y) hderiv' hint)
  have hInt' : L x - L 1 = ∫ y in (1 : ℝ)..x, (1 / y) := by
    simpa using hInt.symm
  have hInt'' : L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by
    calc
      L x = L x - L 1 + L 1 := (sub_add_cancel (L x) (L 1)).symm
      _ = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by simp [hInt']
  have hlog : ∫ y in (1 : ℝ)..x, (1 / y) = Real.log x := by
    simpa using (integral_one_div_of_pos (a := (1 : ℝ)) (b := x) (ha := zero_lt_one) (hb := hx))
  calc
    L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := hInt''
    _ = ∫ y in (1 : ℝ)..x, (1 / y) := by simp [hL1]
    _ = Real.log x := hlog

/-- Two functions satisfying the logarithm laws agree at every positive argument. -/
lemma logAxioms_unique_on_pos {L₁ L₂ : ℝ → ℝ} (hL₁ : LogAxioms L₁) (hL₂ : LogAxioms L₂)
    {x : ℝ} (hx : 0 < x) : L₁ x = L₂ x := by
  calc
    L₁ x = Real.log x := logAxioms_eq_log_on_pos hL₁ hx
    _ = L₂ x := (logAxioms_eq_log_on_pos hL₂ hx).symm

/-- There exists a real function satisfying the logarithm laws, unique on positive arguments. -/
theorem exists_unique_log_function :
    ∃ L : ℝ → ℝ, LogAxioms L ∧ ∀ L', LogAxioms L' → ∀ {x}, 0 < x → L' x = L x := by
  refine ⟨Real.log, log_satisfies_LogAxioms, ?_⟩
  intro L' hL' x hx
  exact logAxioms_eq_log_on_pos hL' hx
