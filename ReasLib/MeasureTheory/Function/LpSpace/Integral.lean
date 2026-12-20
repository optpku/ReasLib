/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Pointwise representatives of Bochner integrals in Lᵖ

For an integrable family of Lᵖ functions with a jointly measurable representative,
we can integrate that representative at almost every point. We test against
indicators of finite-measure sets so the underlying measure need only be σ-finite.
-/

public section

noncomputable section

open Filter Function Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {Y T X : Type*} [MeasurableSpace Y] [MeasurableSpace T] [NormedAddCommGroup X]
  {ν : Measure Y} {μ : Measure T} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
  {S : Set Y} (hS : MeasurableSet S) (hν : ν S ≠ ∞)

/-- Integration on a set of finite measure as a bounded linear map on Lᵖ. -/
def setIntegralCLM [NormedSpace ℝ X] [CompleteSpace X] (hS : MeasurableSet S) (hν : ν S ≠ ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp X p ν →L[ℝ] X := by
  let q := (1 - p⁻¹)⁻¹
  have hq : q.HolderConjugate p := by
    rw [ENNReal.holderConjugate_iff, show q = (1 - p⁻¹)⁻¹ from rfl, inv_inv]
    exact tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr hp.out)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing ν q p (indicatorConstLp q hS hν (1 : ℝ))

theorem setIntegralCLM_apply [NormedSpace ℝ X] [CompleteSpace X] (u : Lp X p ν) :
    setIntegralCLM hS hν p u = ∫ t in S, u t ∂ν := by
  rw [setIntegralCLM, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := (1 - p⁻¹)⁻¹) (hs := hS) (hμs := hν)
    (c := (1 : ℝ))] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht]
  by_cases htS : t ∈ S <;> simp [htS]

theorem setIntegral_norm_le (u : Lp X p ν) :
    (∫ t in S, ‖u t‖ ∂ν) ≤ ‖setIntegralCLM (X := ℝ) hS hν p‖ * ‖u‖ := by
  let v : Lp ℝ p ν := (Lp.memLp u).norm.toLp _
  have hnorm : ‖v‖ = ‖u‖ := by
    rw [show v = (Lp.memLp u).norm.toLp _ from rfl, Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable]
    rfl
  have heq : (∫ t in S, ‖u t‖ ∂ν) = setIntegralCLM hS hν p v := by
    rw [setIntegralCLM_apply]
    exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (Lp.memLp u).norm).symm)
  rw [heq, ← hnorm]
  exact (le_abs_self _).trans ((setIntegralCLM (X := ℝ) hS hν p).le_opNorm v)

variable [NormedSpace ℝ X] [CompleteSpace X] [SigmaFinite ν]

/-- Integrate jointly measurable representatives of a Bochner-integrable family in Lᵖ. -/
theorem coeFn_integral [SFinite μ] {f : T → Lp X p ν} {g : T → Y → X}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable (uncurry g) (μ.prod ν))
    (heq : ∀ᵐ t ∂μ, f t =ᵐ[ν] g t) :
    ⇑(∫ t, f t ∂μ) =ᵐ[ν] fun y => ∫ t, g t y ∂μ := by
  have hprod (S : Set Y) (hS : MeasurableSet S) (hν : ν S < ∞) :
      Integrable (uncurry g) (μ.prod (ν.restrict S)) := by
    let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν⟩
    have hm := hg.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := S)))
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [heq] with t ht
      exact (((Lp.memLp (f t)).restrict S).integrable hp.out).congr (ae_restrict_of_ae ht)
    · apply Integrable.mono' (hf.norm.const_mul ‖setIntegralCLM (X := ℝ) hS hν.ne p‖)
        hm.norm.integral_prod_right'
      filter_upwards [heq] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (integral_congr_ae (ae_restrict_of_ae (ht.fun_comp norm).symm)).trans_le
        (setIntegral_norm_le hS hν.ne (f t))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S hS hν
    let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν⟩
    exact ((Lp.memLp _).restrict S).integrable hp.out
  · exact fun S hS hν => (hprod S hS hν).integral_prod_right
  · intro S hS hν
    rw [← setIntegralCLM_apply hS hν.ne, ← ContinuousLinearMap.integral_comp_comm _ hf]
    refine Eq.trans ?_ (integral_integral_swap (hprod S hS hν))
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [setIntegralCLM_apply]
    exact integral_congr_ae (ae_restrict_of_ae ht)

/-- The representative formula for oriented intervals, including reversed intervals. -/
theorem coeFn_intervalIntegral {f : ℝ → Lp X p ν} {g : ℝ → Y → X} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : AEStronglyMeasurable (uncurry g) (volume.prod ν))
    (heq : ∀ᵐ t, f t =ᵐ[ν] g t) :
    ⇑(∫ t in a..b, f t) =ᵐ[ν] fun y => ∫ t in a..b, g t y := by
  simp only [intervalIntegral]
  apply (coeFn_sub _ _).trans
  exact (coeFn_integral hf.1
    (hg.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
    (ae_restrict_of_ae heq)).sub (coeFn_integral hf.2
    (hg.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
    (ae_restrict_of_ae heq))

end MeasureTheory.Lp
