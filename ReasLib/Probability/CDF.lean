module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.IdentDistrib
public import ReasLib.Probability.DiscreteLaw
public import ReasLib.Probability.Expectation
public import ReasLib.Probability.HasLaw

public section

open MeasureTheory Filter

open scoped BigOperators MeasureTheory Topology

namespace ProbabilityTheory

universe u v

section

open scoped ENNReal

variable {Ω : Type u} {n : ℕ}

/-- The normalized finite empirical measure attached to the sample values
`X₁(ω), …, X_{n+1}(ω)`. -/
private noncomputable def empiricalMeasure (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (X i ω)

private theorem empiricalMeasure_isProbabilityMeasure (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    IsProbabilityMeasure (empiricalMeasure X ω) := by
  refine ⟨?_⟩
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have htop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  rw [empiricalMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simpa [Measure.dirac_apply_of_mem (Set.mem_univ _)] using ENNReal.inv_mul_cancel hne htop

/-- The empirical cumulative distribution function of a finite real sample family `X` maps
`ω` to the CDF of the normalized Dirac sum at the values `X i ω`. At a threshold `x` it gives
the average of the indicators `if X i ω ≤ x then 1 else 0`. -/
noncomputable def empiricalCDF (X : Fin (n + 1) → Ω → ℝ) : Ω → ℝ → ℝ :=
  fun ω x ↦ cdf (empiricalMeasure X ω) x

/-- The empirical cumulative distribution function takes values in the unit interval. -/
theorem empiricalCDF_mem_Icc (X : Fin (n + 1) → Ω → ℝ) (x : ℝ) (ω : Ω) :
    empiricalCDF X ω x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg (empiricalMeasure X ω) x, cdf_le_one (empiricalMeasure X ω) x⟩

/-- At `x`, the empirical cumulative distribution function is the average of the indicators
that the sample values at `ω` belong to the closed lower ray `Set.Iic x`. -/
theorem empiricalCDF_apply (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) (x : ℝ) :
    empiricalCDF X ω x =
      (∑ i : Fin (n + 1), if X i ω ≤ x then (1 : ℝ) else 0) / (n + 1 : ℝ) := by
  have hdirac :
      ((∑ i : Fin (n + 1), Measure.dirac (X i ω)) (Set.Iic x)).toReal =
        ∑ i : Fin (n + 1), if X i ω ≤ x then (1 : ℝ) else 0 := by
    rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
    by_cases hix : X i ω ≤ x <;> simp [hix]
  have hnat : ((n + 1 : ℕ) : ℝ≥0∞).toReal = (n + 1 : ℝ) := by
    simpa using ENNReal.toReal_natCast (n + 1)
  rw [empiricalCDF, @cdf_eq_real _ (empiricalMeasure_isProbabilityMeasure X ω) x, measureReal_def,
    empiricalMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, hdirac,
    ENNReal.toReal_inv, hnat, div_eq_mul_inv, mul_comm]

end

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If a real random variable `X` has law `μ` under a probability measure `P`, the cumulative
distribution function of `μ` at `x` is the probability of the event `X ≤ x`. -/
theorem HasLaw.cdf_eq_real_preimage_Iic {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {μ : Measure ℝ} (hX : HasLaw X μ P) (x : ℝ) :
    cdf μ x = P.real (X ⁻¹' Set.Iic x) := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  calc
    cdf μ x = μ.real (Set.Iic x) := @cdf_eq_real μ hμ x
    _ = P.real (X ⁻¹' Set.Iic x) :=
      (hX.measureReal_eq (p := fun y : ℝ => y ≤ x) measurableSet_Iic).symm

/-- For a measurable real random variable `X` under a probability measure `P`, the cumulative
distribution function of the pushforward law `P.map X` at `x` is the probability of the event
`X ≤ x`. -/
theorem cdf_map_eq_real_preimage_Iic (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    cdf (P.map X) x = P.real (X ⁻¹' Set.Iic x) :=
  (hasLaw_map P hX).cdf_eq_real_preimage_Iic x

/-- The Stieltjes measure of the cumulative distribution function of the law of a measurable
real random variable under a probability measure is the law itself. -/
theorem measure_cdf_map {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) : (cdf (μ.map X)).measure = μ.map X := by
  exact @measure_cdf (μ.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable)

/-- Two measurable real random variables on possibly different probability spaces are identically
distributed exactly when their pushforward laws have the same cumulative distribution function. -/
theorem identDistrib_iff_cdf_eq
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    IdentDistrib X Y μ ν ↔ cdf (Measure.map X μ) = cdf (Measure.map Y ν) := by
  constructor
  · intro hXY
    exact congrArg cdf hXY.map_eq
  · intro hCDF
    refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
    calc
      Measure.map X μ = (cdf (Measure.map X μ)).measure := (measure_cdf_map hX).symm
      _ = (cdf (Measure.map Y ν)).measure := by
        rw [hCDF]
      _ = Measure.map Y ν := measure_cdf_map hY

/-- The expectation of a measurable real random variable under a probability measure equals the
integral of the identity against the Stieltjes measure of its law's cumulative distribution
function. -/
theorem integral_eq_integral_cdf {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) : μ[X] = ∫ x, x ∂(cdf (μ.map X)).measure := by
  rw [measure_cdf_map hX]
  exact integral_eq_integral_map hX

/-- If a real random variable `X` under a probability measure `μ` has a density with respect to
volume, the cumulative distribution function of its law at `x` is the real value of the
Lebesgue integral of its density over `Set.Iic x`. -/
theorem cdf_map_eq_setLIntegral_pdf {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    [HasPDF X μ] (x : ℝ) :
    cdf (μ.map X) x = (∫⁻ t in Set.Iic x, pdf X μ volume t ∂volume).toReal := by
  have hprob : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map (HasPDF.aemeasurable X μ volume)
  calc
    cdf (μ.map X) x = (μ.map X).real (Set.Iic x) := @cdf_eq_real (μ.map X) hprob x
    _ = (∫⁻ t in Set.Iic x, pdf X μ volume t ∂volume).toReal := by
      rw [measureReal_def, map_eq_setLIntegral_pdf X μ volume measurableSet_Iic]

/-- A real Stieltjes function `F` with limits `0` at `−∞` and `1` at `+∞` is the cumulative
distribution function of a measurable real random variable on the canonical Stieltjes
probability space with measure `F.measure`. The identity map realizes `F`. -/
theorem exists_measurable_cdf_map_eq
    (F : StieltjesFunction ℝ) (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1)) :
    ∃ X : ℝ → ℝ, Measurable X ∧ cdf (F.measure.map X) = F := by
  refine ⟨fun x ↦ x, ?_, ?_⟩
  · exact measurable_id'
  · -- The identity pushforward preserves the Stieltjes measure.
    rw [MeasureTheory.Measure.map_id']
    simpa using ProbabilityTheory.cdf_measure_stieltjesFunction F hF0 hF1

/-- The jump of the cumulative distribution function of a real probability measure at `x`
equals the real mass of the singleton `{x}`. -/
theorem cdf_sub_leftLim_eq_real_singleton (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    cdf ν x - Function.leftLim (cdf ν) x = ν.real {x} := by
  have hnonneg : 0 ≤ cdf ν x - Function.leftLim (cdf ν) x :=
    sub_nonneg.mpr ((monotone_cdf ν).leftLim_le le_rfl)
  calc
    cdf ν x - Function.leftLim (cdf ν) x = ((cdf ν).measure {x}).toReal := by
      rw [StieltjesFunction.measure_singleton, ENNReal.toReal_ofReal hnonneg]
    _ = ν.real {x} := by rw [measure_cdf, measureReal_def]

end ProbabilityTheory

namespace PMF

open ProbabilityTheory

/-- The cumulative distribution function of a real probability mass function's measure at `x`
is the sum of its real masses at points at or below `x`. -/
theorem cdf_toMeasure_eq_tsum (p : PMF ℝ) (x : ℝ) :
    cdf p.toMeasure x = ∑' y, (Set.Iic x).indicator (fun t ↦ (p t).toReal) y := by
  have hfinite : ∀ y, (Set.Iic x).indicator p y ≠ ⊤ := by
    intro y
    by_cases hy : y ≤ x
    · simpa [Set.indicator, Set.mem_Iic, hy] using p.apply_ne_top y
    · simp [Set.indicator, Set.mem_Iic, hy]
  rw [cdf_eq_real, measureReal_def, PMF.toMeasure_apply_eq_tsum]
  rw [ENNReal.tsum_toReal_eq hfinite]
  apply tsum_congr
  intro y
  by_cases hy : y ≤ x <;> simp [Set.indicator, Set.mem_Iic, hy]

/-- The jump at `x` of the cumulative distribution function of a real probability mass
function's measure is the real point mass at `x`. -/
theorem cdf_toMeasure_sub_leftLim (p : PMF ℝ) (x : ℝ) :
    cdf p.toMeasure x - Function.leftLim (cdf p.toMeasure) x = (p x).toReal := by
  rw [cdf_sub_leftLim_eq_real_singleton, measureReal_def,
    p.toMeasure_apply_singleton x (measurableSet_singleton x)]

end PMF

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The cumulative distribution function of the law of a discrete real random variable at `x`
is the sum of the recovered real point masses at or below `x`. -/
theorem HasDiscreteLaw.cdf_map_eq_tsum (hX : HasDiscreteLaw μ X) (x : ℝ) :
    cdf (μ.map X) x = ∑' y, (Set.Iic x).indicator (fun t ↦ (hX.pmf t).toReal) y := by
  rw [hX.hasLaw_pmf.map_eq]
  exact hX.pmf.cdf_toMeasure_eq_tsum x

/-- The jump at `x` of the cumulative distribution function of the law of a discrete real
random variable is its recovered real point mass at `x`. -/
theorem HasDiscreteLaw.cdf_map_sub_leftLim (hX : HasDiscreteLaw μ X) (x : ℝ) :
    cdf (μ.map X) x - Function.leftLim (cdf (μ.map X)) x = (hX.pmf x).toReal := by
  rw [hX.hasLaw_pmf.map_eq]
  exact hX.pmf.cdf_toMeasure_sub_leftLim x

end ProbabilityTheory
