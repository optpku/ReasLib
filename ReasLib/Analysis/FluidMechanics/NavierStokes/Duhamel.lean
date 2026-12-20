/-
Source: https://github.com/openai/math
-/

/- Adapted from the periodic and tail-space Duhamel proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time derivative of a Duhamel integral -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory
open scoped Topology

namespace ReasLib

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K L : ℝ → ℝ → E}

omit [CompleteSpace E] in
theorem hasDerivAt_parametricIntervalIntegral (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..b, K s r) (∫ r in a..b, L t r) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ uIcc a b) hL.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := K) (F' := L) (bound := fun _ => C) (s := Ioo (t-1) (t+1))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall (fun s => (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      ((hL.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (fun r hr s hs => hC (s,r) ⟨⟨hs.1.le, hs.2.le⟩, uIoc_subset_uIcc hr⟩))
      intervalIntegrable_const
      (Eventually.of_forall (fun r _ s _ => hd s r))).2

theorem hasDerivAt_variableIntervalIntegral (hK : Continuous (uncurry K)) (hL : Continuous (uncurry L))
    (hd : ∀ t r, HasDerivAt (fun s => K s r) (L t r) t) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, K s r)
      ((∫ r in a..t, L t r) + K t t) t := by
  let P : ℝ → ℝ → E := fun s b => ∫ r in a..b, K s r
  let Q : ℝ → ℝ → ℝ →L[ℝ] E := fun s b =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (∫ r in a..b, L s r)
  let R : ℝ → ℝ → ℝ →L[ℝ] E := fun s b => (1 : ℝ →L[ℝ] ℝ).smulRight (K s b)
  have dQ : ∀ s b, HasFDerivAt (fun x => P x b) (Q s b) s := by
    intro s b
    exact (hasDerivAt_parametricIntervalIntegral hK hL hd a b s).hasFDerivAt
  have dR : ∀ s b, HasFDerivAt (P s) (R s b) b := by
    intro s b
    have hc : Continuous (K s) := hK.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a b)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasFDerivAt
  have cQ : Continuous (uncurry Q) := by
    apply (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp
    exact intervalIntegral.continuous_parametric_primitive_of_continuous hL
  have cR : Continuous (uncurry R) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp hK
  have hh := (hasStrictFDerivAt_uncurry_coprod (f := P) (f₁ := Q) (f₂ := R) (u := (t,t))
    (Eventually.of_forall (fun p => dQ p.1 p.2))
    (Eventually.of_forall (fun p => dR p.1 p.2)) cQ.continuousAt cR.continuousAt).hasFDerivAt
  have hc := hh.comp_hasDerivAt (f := fun s : ℝ => (s,s)) t ((hasDerivAt_id t).prodMk (hasDerivAt_id t))
  change HasDerivAt (fun s => ∫ r in a..s, K s r) (Q t t 1 + R t t 1) t at hc
  simpa only [Q, R, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using hc

end

/-- Differentiating a time-translated kernel under a moving integral adds its
zero-time value at the current forcing term. -/
theorem hasDerivAt_duhamelIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K D : ℝ → X → E} {F : ℝ → X}
    (hK : Continuous (uncurry K)) (hD : Continuous (uncurry D))
    (hd : ∀ x s, HasDerivAt (fun u => K u x) (D s x) s)
    (hF : Continuous F) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, K (s - r) (F r))
      ((∫ r in a..t, D (t - r) (F r)) + K 0 (F t)) t := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.1 - p.2, F p.2)) :=
    (continuous_fst.sub continuous_snd).prodMk (hF.comp continuous_snd)
  have h (s r : ℝ) : HasDerivAt (fun u => K (u - r) (F r)) (D (s - r) (F r)) s := by
    simpa only [one_smul, comp_def, id_eq] using
      (hd (F r) (s - r)).scomp s ((hasDerivAt_id s).sub_const r)
  simpa only [sub_self] using hasDerivAt_variableIntervalIntegral
    (K := fun s r => K (s - r) (F r)) (L := fun s r => D (s - r) (F r))
    (hK.comp hc) (hD.comp hc) h a t

/-- A Volterra integral at time `t ≤ T` depends only on kernel values with
nonnegative elapsed time and lag in `[0,T]`. -/
theorem integral_timeLag_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : ℝ → E} {t T : ℝ} (ht : t ≤ T)
    (h : ∀ s ∈ Ioc 0 t, t - s ∈ Icc 0 T → K s = L s) :
    (∫ s in Ioc 0 t, K s) = ∫ s in Ioc 0 t, L s := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact h s hs ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1.le).trans ht⟩

/-- The time-translated kernel in a Duhamel integral on `0..t` is evaluated
only at nonnegative elapsed times when `t ≥ 0`. -/
theorem duhamelIntegral_congr_of_nonneg {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : ℝ → X → E} {F : ℝ → X} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ s ≥ 0, ∀ x, K s x = L s x) :
    (∫ r in (0 : ℝ)..t, K (t - r) (F r)) = ∫ r in (0 : ℝ)..t, L (t - r) (F r) := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  exact h (t - r) (sub_nonneg.mpr hr.2) (F r)

/-- A jointly continuous time-lag kernel applied to a continuous forcing
curve is integrable over a bounded half-open interval. -/
theorem integrableOn_timeLag {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {K : ℝ → X → E} {F : ℝ → X}
    (hK : Continuous (uncurry K)) (hF : Continuous F) (a b t : ℝ) :
    IntegrableOn (fun s => K s (F (t - s))) (Ioc a b) := by
  have hp : Continuous (fun s : ℝ => (s, F (t - s))) :=
    continuous_id.prodMk (hF.comp (continuous_const.sub continuous_id))
  exact (hK.comp hp).integrableOn_Ioc

/-- Two integrable contributions can be combined before integration if
their sum agrees pointwise with the combined source on the integration set. -/
theorem setIntegral_add_eq_of_eqOn {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {s : Set α} {f g h : α → E} (hs : MeasurableSet s)
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hh : ∀ x ∈ s, f x + g x = h x) :
    (∫ x in s, f x ∂μ) + (∫ x in s, g x ∂μ) = ∫ x in s, h x ∂μ := by
  rw [← integral_add hf hg]
  exact setIntegral_congr_fun hs hh

/-- Reflection about the midpoint interchanges elapsed and forcing time
in a Volterra integral on a nonnegative interval. -/
theorem setIntegral_timeLag_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ → ℝ → E)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc (0 : ℝ) t, K s (t - s)) = ∫ r in (0 : ℝ)..t, K (t - r) r := by
  rw [← intervalIntegral.integral_of_le ht]
  simpa only [sub_sub_cancel, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (f := fun r => K (t - r) r)
      (a := 0) (b := t) t)

end ReasLib
