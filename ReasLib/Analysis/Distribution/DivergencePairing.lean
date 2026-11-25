module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.Distribution.AdmissibleTestField
public import ReasLib.MeasureTheory.Measure.EuclideanDomain

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The divergence pairing `∫_Ω f · div v` against an admissible test field. -/
@[expose]
def admissibleDivergencePairing
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) : ℝ :=
  ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω

/-- The defining integral formula for `admissibleDivergencePairing`. -/
theorem admissibleDivergencePairing_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing f v =
      ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω := rfl

open scoped BigOperators

private theorem admissibleDivergence_memLp_top
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    MeasureTheory.MemLp (admissibleDivergence v) ⊤ (domainMeasure Ω) := by
  let φ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
    (fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ))).ofLp i
  have hcontinuous : Continuous (admissibleDivergence v) := by
    change Continuous (fun x ↦ ∑ i : Fin d, φ i x)
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have happly :
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ v.toTestFunction p.1 p.2) :=
      v.toTestFunction.contDiff.continuous_fderiv_apply (by simp)
    exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i).comp
      (happly.comp (continuous_id.prodMk continuous_const))
  have hsupport : HasCompactSupport (admissibleDivergence v) := by
    have hsum : (∑ i : Fin d, φ i) = admissibleDivergence v := by
      funext x
      simp [φ, admissibleDivergence_def]
    rw [← hsum]
    refine HasCompactSupport.finset_sum (s := Finset.univ) fun i _ ↦ ?_
    exact (v.toTestFunction.hasCompactSupport.fderiv_apply ℝ
      (EuclideanSpace.single i (1 : ℝ))).comp_left
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) rfl
  exact hcontinuous.memLp_top_of_hasCompactSupport hsupport (domainMeasure Ω)

/-- The product of an `L¹(Ω)` representative and the divergence of an admissible test field
is integrable on `Ω`. -/
lemma integrable_mul_admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable (fun x ↦ f x * admissibleDivergence v x) (domainMeasure Ω) := by
  -- The `L¹` representative of `f` pairs integrably with the `L∞` divergence factor.
  have hf : MeasureTheory.MemLp (fun x ↦ f x) 1 (domainMeasure Ω) := by
    simpa using MeasureTheory.Lp.memLp f
  exact hf.integrable_mul (admissibleDivergence_memLp_top v)

/-- Negating the scalar function in the divergence integral gives the pairing against
the negated admissible test field. -/
lemma integral_neg_mul_admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω) =
      admissibleDivergencePairing f v.negate := by
  -- Rewrite the negated divergence through `v.negate` and simplify the pointwise product.
  rw [admissibleDivergencePairing_def]
  simp [admissibleDivergence_negate, mul_comm]

/-- Pairing an `L¹(Ω)` function with the divergence of a fixed admissible test field
defines a continuous real linear functional on `L¹(Ω)`. -/
def admissibleDivergencePairingL1CLM
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) →L[ℝ] ℝ :=
  let divLp := (admissibleDivergence_memLp_top v).toLp (admissibleDivergence v)
  ((ContinuousLinearMap.apply ℝ ℝ) divLp).comp
    (ContinuousLinearMap.lpPairing (μ := domainMeasure Ω) (p := (1 : ENNReal))
      (q := (⊤ : ENNReal)) (ContinuousLinearMap.mul ℝ ℝ))

/-- The fixed-test continuous linear functional evaluates to the integral divergence pairing. -/
theorem admissibleDivergencePairingL1CLM_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    admissibleDivergencePairingL1CLM v f = admissibleDivergencePairing f v := by
  rw [admissibleDivergencePairing_def, admissibleDivergencePairingL1CLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp (admissibleDivergence_memLp_top v)] with x hx
  simp [hx]

end VariationalRegularization
