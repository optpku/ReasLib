/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Abs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn
import ReasLib.MeasureTheory.BorelSpace.EReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Integration of extended real functions

The signed integral of a measurable extended real function is formed
by subtracting the lower integral of its negative part from that of
its positive part. Absolute integrability makes both terms finite.
The wider domain of definition requires at least one of them to be
finite.

The module proves dominated convergence for absolutely integrable
functions, monotone convergence for increasing sequences, and Fatou's
inequality under a common integrable lower bound. It also relates
signed integrals to pushforward measures and to limits of real
Bochner integrals.
-/

@[expose] public section

namespace MeasureTheory.EReal

/-- An extended-real-valued function has finite absolute integral when the lintegral of its absolute value is finite. -/
def HasFiniteAbsIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) : Prop :=
  (∫⁻ x, EReal.abs (f x) ∂ μ) < ⊤

/-- A function on a Euclidean subtype is absolutely integrable when its domain and the function are measurable and its absolute Lebesgue integral is finite. -/
def IsAbsolutelyIntegrableOn {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : Ω → EReal) : Prop :=
  MeasurableSet Ω ∧
    Measurable f ∧
      (∫⁻ x, (f x).abs ∂(MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤

/-- The signed integral of a measurable extended-real-valued function with finite absolute integral is the difference of its positive and negative lintegrals. -/
noncomputable def integral {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : HasFiniteAbsIntegral μ f) : EReal :=
  (fun (_ : Measurable f) (_ : HasFiniteAbsIntegral μ f) =>
    ((∫⁻ x, (_root_.EReal.positivePart f x).toENNReal ∂ μ) : EReal) -
      ((∫⁻ x, (_root_.EReal.negativePart f x).toENNReal ∂ μ) : EReal)) hf_measurable hf_abs

/-- The signed extended-real integral is the difference of the integrals of the positive and negative parts. -/
theorem integral_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : HasFiniteAbsIntegral μ f) :
    integral μ f hf_measurable hf_abs =
      ((∫⁻ x, (_root_.EReal.positivePart f x).toENNReal ∂ μ) : EReal) -
        ((∫⁻ x, (_root_.EReal.negativePart f x).toENNReal ∂ μ) : EReal) := rfl

/-- An extended-real-valued function dominated in absolute value by a function with finite lintegral has finite absolute integral. -/
lemma HasFiniteAbsIntegral.of_domination
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g : Ω → EReal) (F : Ω → ENNReal)
    (hF_integrable : (∫⁻ x, F x ∂μ) < ⊤)
    (h_dom : ∀ x : Ω, EReal.abs (g x) ≤ (F x : EReal)) :
    HasFiniteAbsIntegral μ g := by
  have h_dom' : ∀ x : Ω, EReal.abs (g x) ≤ F x := by
    intro x
    exact_mod_cast h_dom x
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono h_dom') hF_integrable

/-- Measurable extended-real-valued functions converging pointwise under a measurable bound with finite lintegral have a measurable, absolutely integrable limit, and their signed integrals converge to its signed integral. -/
theorem dominated_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (fSeq : ℕ → Ω → EReal) (f : Ω → EReal)
    (h_measurable : ∀ n : ℕ, Measurable (fSeq n))
    (h_tendsto : ∀ x : Ω, Filter.Tendsto (fun n : ℕ => fSeq n x) Filter.atTop (nhds (f x)))
    (F : Ω → ENNReal) (hF_measurable : Measurable F)
    (hF_integrable :
      (∫⁻ x, F x ∂ μ) < ⊤)
    (h_dom : ∀ n : ℕ, ∀ x : Ω, EReal.abs (fSeq n x) ≤ (F x : EReal)) :
    ∃ (hf_measurable : Measurable f)
      (hf_abs :
        HasFiniteAbsIntegral μ f)
      (hfSeq_abs : ∀ n : ℕ,
        HasFiniteAbsIntegral μ (fSeq n)),
      Filter.Tendsto
        (fun n : ℕ =>
          integral μ
            (fSeq n) (h_measurable n) (hfSeq_abs n))
        Filter.atTop
        (nhds (integral μ
          f hf_measurable hf_abs)) := by
  let posPart : (Ω → EReal) → Ω → ENNReal := fun g x => (max (g x) 0).toENNReal
  let negPart : (Ω → EReal) → Ω → ENNReal := fun g x => (max (-g x) 0).toENNReal
  have hf_measurable : Measurable f := by
    refine measurable_of_tendsto_metrizable h_measurable ?_
    rw [tendsto_pi_nhds]
    exact h_tendsto
  have hfSeq_abs : ∀ n : ℕ, HasFiniteAbsIntegral μ (fSeq n) := by
    intro n
    refine HasFiniteAbsIntegral.of_domination μ (fSeq n) F hF_integrable ?_
    intro x
    exact h_dom n x
  have h_pos_measurable : ∀ n : ℕ, Measurable (posPart (fSeq n)) := by
    intro n
    change Measurable (fun x => (max (fSeq n x) 0).toENNReal)
    exact ((h_measurable n).max measurable_const).ereal_toENNReal
  have h_neg_measurable : ∀ n : ℕ, Measurable (negPart (fSeq n)) := by
    intro n
    change Measurable (fun x => (max (-fSeq n x) 0).toENNReal)
    exact (((h_measurable n).neg).max measurable_const).ereal_toENNReal
  have h_pos_bound_pointwise : ∀ n : ℕ, ∀ x : Ω, posPart (fSeq n) x ≤ F x := by
    intro n x
    change (max (fSeq n x) 0).toENNReal ≤ F x
    have hdomCast : EReal.abs (fSeq n x) ≤ F x := by
      exact_mod_cast h_dom n x
    exact (_root_.EReal.positivePart_toENNReal_le_abs (fSeq n x)).trans hdomCast
  have h_neg_bound_pointwise : ∀ n : ℕ, ∀ x : Ω, negPart (fSeq n) x ≤ F x := by
    intro n x
    change (max (-fSeq n x) 0).toENNReal ≤ F x
    have hdomCast : EReal.abs (fSeq n x) ≤ F x := by
      exact_mod_cast h_dom n x
    exact (_root_.EReal.negativePart_toENNReal_le_abs (fSeq n x)).trans hdomCast
  have h_pos_bound : ∀ n : ℕ, posPart (fSeq n) ≤ᵐ[μ] F := by
    intro n
    exact Filter.Eventually.of_forall (h_pos_bound_pointwise n)
  have h_neg_bound : ∀ n : ℕ, negPart (fSeq n) ≤ᵐ[μ] F := by
    intro n
    exact Filter.Eventually.of_forall (h_neg_bound_pointwise n)
  have h_pos_cont : Continuous (fun z : EReal => (max z 0).toENNReal) :=
    (continuous_id.max continuous_const).ereal_toENNReal
  have h_neg_cont : Continuous (fun z : EReal => (max (-z) 0).toENNReal) := by
    simpa using (continuous_neg.max continuous_const).ereal_toENNReal
  have h_pos_tendsto_pointwise :
      ∀ x : Ω, Filter.Tendsto (fun n : ℕ => posPart (fSeq n) x) Filter.atTop
        (nhds (posPart f x)) := by
    intro x
    change Filter.Tendsto (fun n : ℕ => (max (fSeq n x) 0).toENNReal) Filter.atTop
      (nhds ((max (f x) 0).toENNReal))
    exact (h_pos_cont.tendsto (f x)).comp (h_tendsto x)
  have h_neg_tendsto_pointwise :
      ∀ x : Ω, Filter.Tendsto (fun n : ℕ => negPart (fSeq n) x) Filter.atTop
        (nhds (negPart f x)) := by
    intro x
    change Filter.Tendsto (fun n : ℕ => (max (-fSeq n x) 0).toENNReal) Filter.atTop
      (nhds ((max (-f x) 0).toENNReal))
    exact (h_neg_cont.tendsto (f x)).comp (h_tendsto x)
  have h_pos_tendsto_lintegral :
      Filter.Tendsto (fun n : ℕ => ∫⁻ x, posPart (fSeq n) x ∂μ) Filter.atTop
        (nhds (∫⁻ x, posPart f x ∂μ)) := by
    refine MeasureTheory.tendsto_lintegral_of_dominated_convergence F h_pos_measurable h_pos_bound
      (ne_of_lt hF_integrable) ?_
    exact Filter.Eventually.of_forall h_pos_tendsto_pointwise
  have h_neg_tendsto_lintegral :
      Filter.Tendsto (fun n : ℕ => ∫⁻ x, negPart (fSeq n) x ∂μ) Filter.atTop
        (nhds (∫⁻ x, negPart f x ∂μ)) := by
    refine MeasureTheory.tendsto_lintegral_of_dominated_convergence F h_neg_measurable h_neg_bound
      (ne_of_lt hF_integrable) ?_
    exact Filter.Eventually.of_forall h_neg_tendsto_pointwise
  have h_pos_integral_bound_seq :
      ∀ n : ℕ, (∫⁻ x, posPart (fSeq n) x ∂μ) ≤ (∫⁻ x, F x ∂μ) := by
    intro n
    exact MeasureTheory.lintegral_mono (h_pos_bound_pointwise n)
  have h_neg_integral_bound_seq :
      ∀ n : ℕ, (∫⁻ x, negPart (fSeq n) x ∂μ) ≤ (∫⁻ x, F x ∂μ) := by
    intro n
    exact MeasureTheory.lintegral_mono (h_neg_bound_pointwise n)
  have h_pos_integral_bound : (∫⁻ x, posPart f x ∂μ) ≤ (∫⁻ x, F x ∂μ) := by
    exact le_of_tendsto h_pos_tendsto_lintegral (Filter.Eventually.of_forall h_pos_integral_bound_seq)
  have h_neg_integral_bound : (∫⁻ x, negPart f x ∂μ) ≤ (∫⁻ x, F x ∂μ) := by
    exact le_of_tendsto h_neg_tendsto_lintegral (Filter.Eventually.of_forall h_neg_integral_bound_seq)
  have h_pos_lt_top : (∫⁻ x, posPart f x ∂μ) < ⊤ :=
    lt_of_le_of_lt h_pos_integral_bound hF_integrable
  have h_neg_lt_top : (∫⁻ x, negPart f x ∂μ) < ⊤ :=
    lt_of_le_of_lt h_neg_integral_bound hF_integrable
  have h_neg_measurable_f : Measurable (negPart f) := by
    change Measurable (fun x => (max (-f x) 0).toENNReal)
    exact ((hf_measurable.neg).max measurable_const).ereal_toENNReal
  have h_abs_pointwise : ∀ x : Ω, EReal.abs (f x) ≤ posPart f x + negPart f x := by
    intro x
    change EReal.abs (f x) ≤ (max (f x) 0).toENNReal + (max (-f x) 0).toENNReal
    exact (_root_.EReal.abs_eq_positivePart_add_negativePart (f x)).le
  have h_abs_lintegral_le :
      (∫⁻ x, EReal.abs (f x) ∂μ) ≤ (∫⁻ x, posPart f x + negPart f x ∂μ) :=
    MeasureTheory.lintegral_mono h_abs_pointwise
  have h_pos_neg_lintegral :
      (∫⁻ x, posPart f x + negPart f x ∂μ) =
        (∫⁻ x, posPart f x ∂μ) + (∫⁻ x, negPart f x ∂μ) := by
    exact MeasureTheory.lintegral_add_right (posPart f) h_neg_measurable_f
  have h_sum_lt_top :
      (∫⁻ x, posPart f x ∂μ) + (∫⁻ x, negPart f x ∂μ) < ⊤ := by
    exact (ENNReal.add_lt_top).2 ⟨h_pos_lt_top, h_neg_lt_top⟩
  have hf_abs : HasFiniteAbsIntegral μ f := by
    refine lt_of_le_of_lt ?_ h_sum_lt_top
    calc
      (∫⁻ x, EReal.abs (f x) ∂μ) ≤ (∫⁻ x, posPart f x + negPart f x ∂μ) :=
        h_abs_lintegral_le
      _ = (∫⁻ x, posPart f x ∂μ) + (∫⁻ x, negPart f x ∂μ) :=
        h_pos_neg_lintegral
  have h_pos_tendsto_ereal :
      Filter.Tendsto (fun n : ℕ => ((∫⁻ x, posPart (fSeq n) x ∂μ) : EReal)) Filter.atTop
        (nhds (((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal)) := by
    exact (continuous_coe_ennreal_ereal.tendsto _).comp h_pos_tendsto_lintegral
  have h_neg_tendsto_ereal :
      Filter.Tendsto (fun n : ℕ => ((∫⁻ x, negPart (fSeq n) x ∂μ) : EReal)) Filter.atTop
        (nhds (((∫⁻ x, negPart f x ∂μ) : ENNReal) : EReal)) := by
    exact (continuous_coe_ennreal_ereal.tendsto _).comp h_neg_tendsto_lintegral
  refine ⟨hf_measurable, hf_abs, hfSeq_abs, ?_⟩
  have h_pos_ne_top_ereal : (((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal) ≠ ⊤ := by
    intro h
    exact h_pos_lt_top.ne (EReal.coe_ennreal_eq_top_iff.mp h)
  have h_pos_ne_bot_ereal : (((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal) ≠ ⊥ :=
    EReal.coe_ennreal_ne_bot _
  have h_integral_tendsto_ereal :
      Filter.Tendsto
        (fun n : ℕ =>
          (((∫⁻ x, posPart (fSeq n) x ∂μ) : ENNReal) : EReal) -
            (((∫⁻ x, negPart (fSeq n) x ∂μ) : ENNReal) : EReal))
        Filter.atTop
        (nhds
          ((((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal) -
            (((∫⁻ x, negPart f x ∂μ) : ENNReal) : EReal))) := by
    have hcontAdd :
        ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
          ((((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal),
            -((((∫⁻ x, negPart f x ∂μ) : ENNReal) : EReal))) := by
      exact EReal.continuousAt_add (Or.inl h_pos_ne_top_ereal) (Or.inl h_pos_ne_bot_ereal)
    have h_add_tendsto :
        Filter.Tendsto
          (fun n : ℕ =>
            (((∫⁻ x, posPart (fSeq n) x ∂μ) : ENNReal) : EReal) +
              -((((∫⁻ x, negPart (fSeq n) x ∂μ) : ENNReal) : EReal)))
          Filter.atTop
          (nhds
            ((((∫⁻ x, posPart f x ∂μ) : ENNReal) : EReal) +
              -((((∫⁻ x, negPart f x ∂μ) : ENNReal) : EReal)))) := by
      exact hcontAdd.tendsto.comp (h_pos_tendsto_ereal.prodMk_nhds h_neg_tendsto_ereal.neg)
    simpa [sub_eq_add_neg] using h_add_tendsto
  simpa [integral, _root_.EReal.positivePart, _root_.EReal.negativePart, posPart, negPart] using
    h_integral_tendsto_ereal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable extended-real-valued function is integrable if its absolute value has finite
lower integral, expressed by applying `HasFiniteIntegral` to the `ENNReal`-valued absolute
value. -/
def Integrable (f : Ω → EReal) (μ : Measure Ω) : Prop :=
  Measurable f ∧ HasFiniteIntegral (fun ω ↦ (f ω).abs) μ

/-- An extended-real-valued function is integrable exactly when it is measurable and its
absolute value has finite lower integral. -/
theorem integrable_iff {f : Ω → EReal} {μ : Measure Ω} :
    Integrable f μ ↔ Measurable f ∧ HasFiniteAbsIntegral μ f := by
  simp only [Integrable, HasFiniteAbsIntegral, hasFiniteIntegral_def, _root_.enorm_eq_self]

/-- If `X` is measurable and the extended-real-valued function `f` is integrable against
the pushforward measure `μ.map X`, then `f ∘ X` is integrable against `μ`. -/
theorem Integrable.comp_of_map {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {X : Ω → Ω'} (hX : Measurable X) {f : Ω' → EReal}
    (hf : Integrable f (μ.map X)) : Integrable (f ∘ X) μ := by
  obtain ⟨hf_meas, hf_abs⟩ := integrable_iff.mp hf
  -- Transport the absolute-value lower integral back across the pushforward measure.
  have habs : ∫⁻ ω, (f (X ω)).abs ∂μ = ∫⁻ x, (f x).abs ∂μ.map X := by
    simpa only [Function.comp_apply] using
      (lintegral_map (_root_.EReal.measurable_abs.comp hf_meas) hX).symm
  refine integrable_iff.mpr ⟨hf_meas.comp hX, ?_⟩
  simpa only [HasFiniteAbsIntegral, Function.comp_apply, habs] using hf_abs

/-- The signed extended-real integral is defined for a measurable function when at least one of
its positive and negative parts has finite lower integral. -/
def IntegralDefined (f : Ω → EReal) (μ : Measure Ω) : Prop :=
  Measurable f ∧
    (HasFiniteIntegral (fun ω ↦ (f ω).toENNReal) μ ∨
      HasFiniteIntegral (fun ω ↦ (-f ω).toENNReal) μ)

private theorem toENNReal_max_zero (z : EReal) : (max z 0).toENNReal = z.toENNReal := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, _root_.EReal.toENNReal_zero, _root_.EReal.toENNReal_of_nonpos hz]
  · rw [max_eq_left hz]

/-- The positive part of an integrable extended-real-valued function has finite lower integral. -/
theorem Integrable.hasFiniteIntegral_toENNReal {f : Ω → EReal} {μ : Measure Ω}
    (hf : Integrable f μ) :
    HasFiniteIntegral (fun ω ↦ (f ω).toENNReal) μ := by
  have hf_abs := (integrable_iff.mp hf).2
  simp only [hasFiniteIntegral_def, _root_.enorm_eq_self]
  exact lt_of_le_of_lt (lintegral_mono fun ω ↦ by
    simpa only [toENNReal_max_zero] using _root_.EReal.positivePart_toENNReal_le_abs (f ω)) hf_abs

/-- The negative part of an integrable extended-real-valued function has finite lower integral. -/
theorem Integrable.hasFiniteIntegral_neg_toENNReal {f : Ω → EReal} {μ : Measure Ω}
    (hf : Integrable f μ) :
    HasFiniteIntegral (fun ω ↦ (-f ω).toENNReal) μ := by
  have hf_abs := (integrable_iff.mp hf).2
  simp only [hasFiniteIntegral_def, _root_.enorm_eq_self]
  exact lt_of_le_of_lt (lintegral_mono fun ω ↦ by
    simpa only [toENNReal_max_zero] using _root_.EReal.negativePart_toENNReal_le_abs (f ω)) hf_abs

/-- Every integrable extended-real-valued function lies in the domain of the signed integral. -/
theorem Integrable.defined {f : Ω → EReal} {μ : Measure Ω} (hf : Integrable f μ) :
    IntegralDefined f μ :=
  ⟨hf.1, Or.inl hf.hasFiniteIntegral_toENNReal⟩

/-- A measurable extended-real-valued function with an almost-everywhere integrable lower bound
lies in the domain of the signed integral. -/
theorem integralDefined_of_ae_le {f g : Ω → EReal} {μ : Measure Ω}
    (hg : Integrable g μ) (hf_meas : Measurable f) (hgf : g ≤ᵐ[μ] f) :
    IntegralDefined f μ := by
  refine ⟨hf_meas, Or.inr ?_⟩
  have hg_neg := hg.hasFiniteIntegral_neg_toENNReal
  simp only [hasFiniteIntegral_def, _root_.enorm_eq_self] at hg_neg ⊢
  have hneg_mono : ∀ᵐ ω ∂μ, (-f ω).toENNReal ≤ (-g ω).toENNReal :=
    hgf.mono fun _ hω ↦ _root_.EReal.toENNReal_le_toENNReal (_root_.EReal.neg_le_neg_iff.mpr hω)
  exact lt_of_le_of_lt (lintegral_mono_ae hneg_mono) hg_neg

/-- On its domain of definition, the signed extended-real integral is the difference of the
lower integrals of the positive and negative parts, taken in the extended reals. -/
noncomputable def integralOfDefined (f : Ω → EReal) (μ : Measure Ω)
    (_ : IntegralDefined f μ) : EReal :=
  ((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal)

/-- The signed integral of a function in its domain of definition evaluates to the difference
of its positive and negative lower integrals. -/
@[simp] theorem integralOfDefined_def {f : Ω → EReal} {μ : Measure Ω}
    (hf : IntegralDefined f μ) :
    integralOfDefined f μ hf =
      ((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal) :=
  rfl

/-- For a measurable map `X` and an extended-real-valued function `f` integrable against
`μ.map X`, the signed integral against `μ.map X` equals the signed integral of `f ∘ X`
against `μ`. -/
theorem integralOfDefined_map {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {X : Ω → Ω'} (hX : Measurable X) {f : Ω' → EReal}
    (hf : Integrable f (μ.map X)) :
    integralOfDefined f (μ.map X) hf.defined =
      integralOfDefined (f ∘ X) μ (Integrable.comp_of_map hX hf).defined := by
  -- Transport the positive and negative lower integrals separately through the pushforward.
  have hpos : ∫⁻ ω, (f (X ω)).toENNReal ∂μ = ∫⁻ x, (f x).toENNReal ∂μ.map X := by
    simpa only [Function.comp_apply] using (lintegral_map hf.1.ereal_toENNReal hX).symm
  have hneg : ∫⁻ ω, (-f (X ω)).toENNReal ∂μ = ∫⁻ x, (-f x).toENNReal ∂μ.map X := by
    simpa only [Function.comp_apply, Pi.neg_apply] using
      (lintegral_map hf.1.neg.ereal_toENNReal hX).symm
  simp only [integralOfDefined_def, Function.comp_apply, hpos, hneg]

/-- For an integrable extended-real-valued function, the signed integral on the domain where
one part has finite lower integral agrees with the signed integral for functions with finite
absolute integral. -/
theorem integralOfDefined_eq_integral {f : Ω → EReal} {μ : Measure Ω} (hf : Integrable f μ) :
    integralOfDefined f μ hf.defined = integral μ f hf.1 (integrable_iff.mp hf).2 := by
  simp only [integralOfDefined_def, integral_def, _root_.EReal.positivePart_apply,
    _root_.EReal.negativePart_apply, toENNReal_max_zero]

open Filter
open scoped ENNReal Topology

/-- The zeroth term of an almost-everywhere increasing sequence lies below its
almost-everywhere limit. -/
private theorem ae_le_limit_of_ae_monotone_tendsto
    (μ : Measure Ω) {fSeq : ℕ → Ω → EReal} {f : Ω → EReal}
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ fSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    fSeq 0 ≤ᵐ[μ] f := by
  -- On the good set, monotonicity and convergence force each fixed term below the limit.
  filter_upwards [h_mono, h_tendsto] with ω hω_mono hω_tendsto
  simpa using hω_mono.ge_of_tendsto hω_tendsto 0

/-- The negative part of the almost-everywhere increasing limit of an integrable sequence
has finite lower integral because `fSeq 0` is an integrable lower bound. -/
private theorem hasFiniteIntegral_neg_toENNReal_of_monotone_convergence
    (μ : Measure Ω) {fSeq : ℕ → Ω → EReal} {f : Ω → EReal}
    (hfSeq : ∀ n, Integrable (fSeq n) μ)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ fSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    HasFiniteIntegral (fun ω ↦ (-f ω).toENNReal) μ := by
  -- Compare the negative part of the limit against the already integrable negative part of `fSeq 0`.
  have hle : fSeq 0 ≤ᵐ[μ] f :=
    ae_le_limit_of_ae_monotone_tendsto μ h_mono h_tendsto
  have hneg_seq0 : HasFiniteIntegral (fun ω ↦ (-fSeq 0 ω).toENNReal) μ :=
    (hfSeq 0).hasFiniteIntegral_neg_toENNReal
  simp only [hasFiniteIntegral_def, _root_.enorm_eq_self] at hneg_seq0 ⊢
  have hneg_mono : ∀ᵐ ω ∂μ, (-f ω).toENNReal ≤ (-fSeq 0 ω).toENNReal :=
    hle.mono fun ω hω ↦
      _root_.EReal.toENNReal_le_toENNReal (_root_.EReal.neg_le_neg_iff.2 hω)
  exact lt_of_le_of_lt (lintegral_mono_ae hneg_mono) hneg_seq0

/-- The signed extended-real integral is defined for a measurable almost-everywhere increasing
limit of integrable functions. The zeroth term provides an integrable lower bound. -/
theorem integralDefined_of_monotone_convergence
    (μ : Measure Ω) {fSeq : ℕ → Ω → EReal} {f : Ω → EReal}
    (hfSeq : ∀ n, Integrable (fSeq n) μ)
    (hf : Measurable f)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ fSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    IntegralDefined f μ := by
  exact integralDefined_of_ae_le (g := fSeq 0) (hfSeq 0) hf
    (ae_le_limit_of_ae_monotone_tendsto μ h_mono h_tendsto)

/-- Beppo Levi monotone convergence for signed extended-real integrals. If each `fSeq n`
is integrable and the sequence increases almost everywhere to a measurable function `f`,
then the signed integrals converge to the signed integral of `f`. The integrable lower bound
`fSeq 0` ensures that the limit integral is defined and it may equal `+∞`. -/
theorem integralOfDefined_tendsto_of_monotone_convergence
    (μ : Measure Ω) {fSeq : ℕ → Ω → EReal} {f : Ω → EReal}
    (hfSeq : ∀ n, Integrable (fSeq n) μ)
    (hf : Measurable f)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ fSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n ↦ integralOfDefined (fSeq n) μ (hfSeq n).defined) atTop
      (𝓝 (integralOfDefined f μ
        (integralDefined_of_monotone_convergence μ hfSeq hf h_mono h_tendsto))) := by
  have hneg_fin : HasFiniteIntegral (fun ω ↦ (-f ω).toENNReal) μ :=
    hasFiniteIntegral_neg_toENNReal_of_monotone_convergence μ hfSeq h_mono h_tendsto
  -- The positive parts increase almost everywhere to the positive part of the limit.
  have hpos :
      Tendsto (fun n ↦ ∫⁻ ω, (fSeq n ω).toENNReal ∂μ) atTop
        (𝓝 (∫⁻ ω, (f ω).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro n
      exact (hfSeq n).1.ereal_toENNReal.aemeasurable
    · exact h_mono.mono fun ω hω_mono ↦
        fun i j hij ↦ _root_.EReal.toENNReal_le_toENNReal (hω_mono hij)
    · exact h_tendsto.mono fun ω hω_tendsto ↦
        _root_.EReal.continuous_toENNReal.continuousAt.tendsto.comp hω_tendsto
  -- The negative parts decrease almost everywhere and the first has finite lower integral.
  have hneg :
      Tendsto (fun n ↦ ∫⁻ ω, (-fSeq n ω).toENNReal ∂μ) atTop
        (𝓝 (∫⁻ ω, (-f ω).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone ?_ ?_ ?_ ?_
    · intro n
      exact (hfSeq n).1.neg.ereal_toENNReal.aemeasurable
    · exact h_mono.mono fun ω hω_mono ↦
        fun i j hij ↦ _root_.EReal.toENNReal_le_toENNReal (_root_.EReal.neg_le_neg_iff.2 (hω_mono hij))
    · exact ne_of_lt <| by
        simpa only [hasFiniteIntegral_def, _root_.enorm_eq_self] using
          (hfSeq 0).hasFiniteIntegral_neg_toENNReal
    · exact h_tendsto.mono fun ω hω_tendsto ↦
        _root_.EReal.continuous_toENNReal.continuousAt.tendsto.comp
          (continuous_neg.continuousAt.tendsto.comp hω_tendsto)
  have hpos_ereal :
      Tendsto (fun n ↦ ((∫⁻ ω, (fSeq n ω).toENNReal ∂μ) : EReal)) atTop
        (𝓝 (((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal))) := by
    simpa using _root_.EReal.tendsto_coe_ennreal.2 hpos
  have hneg_ereal :
      Tendsto (fun n ↦ ((∫⁻ ω, (-fSeq n ω).toENNReal ∂μ) : EReal)) atTop
        (𝓝 (((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal))) := by
    simpa using _root_.EReal.tendsto_coe_ennreal.2 hneg
  have hneg_ereal_neg :
      Tendsto
        (fun n ↦ -(((∫⁻ ω, (-fSeq n ω).toENNReal ∂μ) : EReal))) atTop
        (𝓝 (-(((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal)))) := by
    exact continuous_neg.continuousAt.tendsto.comp hneg_ereal
  have hneg_limit_ne_top : (∫⁻ ω, (-f ω).toENNReal ∂μ) ≠ ⊤ := by
    exact ne_of_lt <| by
      simpa only [hasFiniteIntegral_def, _root_.enorm_eq_self] using hneg_fin
  -- The negative lower integral is finite at the limit, so addition after negation is continuous.
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (((∫⁻ ω, (f ω).toENNReal ∂μ) : EReal), -((∫⁻ ω, (-f ω).toENNReal ∂μ) : EReal)) :=
    _root_.EReal.continuousAt_add
      (Or.inr fun h ↦ hneg_limit_ne_top
        (_root_.EReal.coe_ennreal_eq_top_iff.mp (_root_.EReal.neg_eq_bot_iff.mp h)))
      (Or.inl (_root_.EReal.coe_ennreal_ne_bot _))
  simp_rw [integralOfDefined_def, sub_eq_add_neg]
  exact hcont.tendsto.comp (hpos_ereal.prodMk_nhds hneg_ereal_neg)

/-- An almost-everywhere lower bound for every term of a sequence
propagates to an almost-everywhere lower bound for the pointwise `liminf`. -/
private theorem ae_le_liminf_of_forall_ae_le
    (μ : Measure Ω) {f : Ω → EReal} {fSeq : ℕ → Ω → EReal}
    (h_lower : ∀ n, f ≤ᵐ[μ] fSeq n) :
    f ≤ᵐ[μ] fun ω ↦ liminf (fun n ↦ fSeq n ω) atTop := by
  -- Pass from the countable family of a.e. bounds to a single a.e. pointwise bound on every term.
  have h_all : ∀ᵐ ω ∂μ, ∀ n, f ω ≤ fSeq n ω := by
    rw [ae_all_iff]
    exact h_lower
  -- Pointwise, the lower bound is at most the infimum of all terms and hence the liminf.
  refine h_all.mono ?_
  intro ω hω
  exact le_trans (le_iInf hω) Filter.iInf_le_liminf

/-- The pointwise liminf of a measurable sequence with a common integrable almost-everywhere
lower bound has a defined signed extended-real integral. The liminf is measurable, and the
lower bound keeps its negative part integrable. -/
theorem integralDefined_liminf
    (μ : Measure Ω) {f : Ω → EReal} {fSeq : ℕ → Ω → EReal}
    (hf : Integrable f μ)
    (hfSeq_meas : ∀ n, Measurable (fSeq n)) (h_lower : ∀ n, f ≤ᵐ[μ] fSeq n) :
    IntegralDefined (fun ω ↦ liminf (fun n ↦ fSeq n ω) atTop) μ := by
  -- The liminf is measurable, and the integrable lower bound `f` keeps the negative part finite.
  exact integralDefined_of_ae_le hf (Measurable.liminf hfSeq_meas)
    (ae_le_liminf_of_forall_ae_le μ h_lower)

/-- Addition of a finite real constant commutes with liminf in `EReal`. -/
private theorem liminf_const_add_real_ereal (u : ℕ → EReal) (c : ℝ) :
    liminf (fun n ↦ (c : EReal) + u n) atTop = (c : EReal) + liminf u atTop := by
  -- The finite constant sequence supplies the upper/lower side conditions in the `EReal` liminf
  -- inequalities, so we get equality by squeezing.
  change liminf ((fun _ : ℕ ↦ (c : EReal)) + u) atTop = (c : EReal) + liminf u atTop
  apply le_antisymm
  · simpa only [Filter.limsup_const, Filter.liminf_const] using
      (_root_.EReal.liminf_add_le (u := fun _ : ℕ ↦ (c : EReal)) (v := u) (f := atTop)
        (Or.inl (by simp)) (Or.inl (by simp)))
  · simpa only [Filter.liminf_const] using
      (_root_.EReal.le_liminf_add (u := fun _ : ℕ ↦ (c : EReal)) (v := u) (f := atTop))

/-- Coercion from `ENNReal` to `EReal` commutes with `liminf`. -/
private theorem coe_ereal_liminf_ennreal (a : ℕ → ENNReal) :
    liminf (fun n ↦ ((a n : ENNReal) : EReal)) atTop = ((liminf a atTop : ENNReal) : EReal) := by
  -- The coercion `ENNReal → EReal` is continuous and monotone, so it preserves `liminf`.
  simpa [Function.comp_def] using
    (Monotone.map_liminf_of_continuousAt (F := atTop)
      (fun _ _ h ↦ by exact_mod_cast h) a continuous_coe_ennreal_ereal.continuousAt).symm

/-- `toENNReal` commutes with `liminf` on `EReal`. -/
private theorem liminf_toENNReal (u : ℕ → EReal) :
    liminf (fun n ↦ (u n).toENNReal) atTop = (liminf u atTop).toENNReal := by
  -- The map `_root_.EReal.toENNReal` is continuous and monotone, so it preserves `liminf`.
  simpa [Function.comp_def] using
    (Monotone.map_liminf_of_continuousAt (F := atTop)
      (fun _ _ h ↦ _root_.EReal.toENNReal_le_toENNReal h) u
      (ContinuousAt.ereal_toENNReal (f := fun x : EReal ↦ x) continuousAt_id)).symm

/-- For real numbers `x ≤ y`, the positive part of `y` plus the negative part of `x`
is the gap `y - x` plus the positive part of `x` and the negative part of `y`. -/
private theorem gap_balance_real (x y : ℝ) (hxy : x ≤ y) :
    ENNReal.ofReal y + ENNReal.ofReal (-x) =
      ((y : EReal) - x).toENNReal + (ENNReal.ofReal x + ENNReal.ofReal (-y)) := by
  -- Rewrite the `ENNReal` equality in `EReal`, where it becomes the usual decomposition into
  -- positive and negative parts of a real.
  apply _root_.EReal.coe_ennreal_eq_coe_ennreal_iff.mp
  simp [_root_.EReal.coe_toENNReal_eq_max]
  have hy' : max y 0 - max (-y) 0 = y := by
    have hy0 := max_zero_sub_eq_self y
    simpa [max_comm] using hy0
  have hx' : max x 0 - max (-x) 0 = x := by
    have hx0 := max_zero_sub_eq_self x
    simpa [max_comm] using hx0
  have hsub : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hsubE : (0 : EReal) ≤ (y : EReal) - x := by
    rw [← _root_.EReal.coe_sub]
    exact_mod_cast hsub
  have hreal :
      max y 0 + max (-x) 0 = max 0 (y - x) + (max x 0 + max (-y) 0) := by
    rw [max_eq_right hsub]
    linarith
  have hrealE :
      (((max y 0 + max (-x) 0 : ℝ) : EReal)) =
        ((max 0 (y - x) + (max x 0 + max (-y) 0) : ℝ) : EReal) := by
    exact_mod_cast hreal
  simpa [_root_.EReal.coe_add, add_assoc, max_eq_right hsub, max_eq_right hsubE] using hrealE

/-- For extended reals `x ≤ y`, the positive part of `y` plus the negative part of `x`
is the nonnegative part of `y - x` plus the positive part of `x` and the negative part of `y`. -/
private theorem gap_balance (x y : EReal) (hxy : x ≤ y) :
    y.toENNReal + (-x).toENNReal = (y - x).toENNReal + (x.toENNReal + (-y).toENNReal) := by
  -- All non-real cases collapse by simplification; the real case is the previous lemma.
  cases x <;> cases y <;> simp at hxy ⊢
  exact gap_balance_real _ _ hxy

/-- Almost everywhere, the liminf of the nonnegative gaps above an integrable lower bound
is the nonnegative gap between the pointwise liminf and that lower bound. -/
private theorem liminf_gap_toENNReal_ae
    (μ : Measure Ω) {f : Ω → EReal} {fSeq : ℕ → Ω → EReal}
    (hf : Integrable f μ)
    (h_lower : ∀ n, f ≤ᵐ[μ] fSeq n) :
    ∀ᵐ ω ∂μ,
      liminf (fun n ↦ (fSeq n ω - f ω).toENNReal) atTop =
        (liminf (fun n ↦ fSeq n ω) atTop - f ω).toENNReal := by
  -- The pointwise lower bound is available simultaneously for all indices almost everywhere.
  have h_all : ∀ᵐ ω ∂μ, ∀ n, f ω ≤ fSeq n ω := by
    rw [ae_all_iff]
    exact h_lower
  -- Integrability makes the lower bound finite almost everywhere, so we may lift it to a real.
  have h_fin_pos : ∀ᵐ ω ∂μ, (f ω).toENNReal < ∞ := by
    exact ae_lt_top (hf.1.ereal_toENNReal) (by
      simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_toENNReal.ne)
  have h_fin_neg : ∀ᵐ ω ∂μ, (-f ω).toENNReal < ∞ := by
    exact ae_lt_top ((hf.1.neg).ereal_toENNReal) (by
      simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_neg_toENNReal.ne)
  filter_upwards [h_all, h_fin_pos, h_fin_neg] with ω hω hpos hneg
  have hne_top : f ω ≠ ⊤ := by
    intro htop
    simp [htop] at hpos
  have hne_bot : f ω ≠ ⊥ := by
    intro hbot
    simp [hbot] at hneg
  lift f ω to ℝ using ⟨hne_top, hne_bot⟩ with r hr
  have hmain :
      liminf (fun n ↦ (fSeq n ω - (r : EReal)).toENNReal) atTop =
        (liminf (fun n ↦ fSeq n ω) atTop - (r : EReal)).toENNReal := by
    -- First move `liminf` through `toENNReal`, then through subtraction of the finite real `r`.
    calc
      liminf (fun n ↦ (fSeq n ω - (r : EReal)).toENNReal) atTop
          = (liminf (fun n ↦ fSeq n ω - (r : EReal)) atTop).toENNReal := by
              exact liminf_toENNReal _
      _ = (liminf (fun n ↦ fSeq n ω) atTop - (r : EReal)).toENNReal := by
        rw [show (fun n ↦ fSeq n ω - (r : EReal)) =
            fun n ↦ ((-r : ℝ) : EReal) + fSeq n ω by
              funext n
              rw [sub_eq_add_neg, _root_.EReal.coe_neg, add_comm]]
        rw [liminf_const_add_real_ereal (u := fun n ↦ fSeq n ω) (-r)]
        simp [sub_eq_add_neg, _root_.EReal.coe_neg, add_comm]
  simpa [hr] using hmain

/-- For real constants `c` and `d`, subtracting `d + c` from `c` in `EReal` gives `-d`. -/
private theorem ereal_alg_aux (c d : ℝ) :
    (c : EReal) - ((d : ℝ) + (c : ℝ)) = (-d : EReal) := by
  -- This is the `EReal` cancellation identity `c - (c + d) = -d`, with the inner sum reordered.
  simpa [add_comm] using (_root_.EReal.sub_add_cancel_left (a := (d : EReal)) (b := c))

/-- Subtracting a finite real is invariant under adding the same finite real to both operands. -/
private theorem ereal_sub_shift (A : EReal) (c d : ℝ) :
    A - d = (A + c) - (d + c) := by
  -- Expand the right-hand side and collapse the inner finite subtraction.
  rw [add_sub_assoc, ereal_alg_aux, sub_eq_add_neg]

/-- Subtracting `d + c` from `F + d` gives `F - c` when `c` and `d` are finite. -/
private theorem ereal_sub_shift_right (F : EReal) (c d : ℝ) :
    (F + d) - (d + c) = F - c := by
  -- This is the previous shift identity, read from right to left with `c` and `d` swapped.
  simpa [add_comm] using (ereal_sub_shift (A := F) (c := d) (d := c)).symm

/-- If a measurable function `g` is bounded below almost everywhere by an integrable function
`f`, its signed extended-real integral is the integral of `f` plus the nonnegative
integral of the gap `g - f`. -/
theorem integralOfDefined_eq_add_lintegral_sub_of_ae_le
    (μ : Measure Ω) {f g : Ω → EReal}
    (hf : Integrable f μ) (hg_meas : Measurable g) (hfg : f ≤ᵐ[μ] g) :
    integralOfDefined g μ (integralDefined_of_ae_le hf hg_meas hfg) =
      integralOfDefined f μ hf.defined + ((∫⁻ ω, (g ω - f ω).toENNReal ∂μ) : EReal) := by
  have hf_neg_meas : Measurable (fun ω ↦ (-f ω).toENNReal) := (hf.1.neg).ereal_toENNReal
  have hg_neg_meas : Measurable (fun ω ↦ (-g ω).toENNReal) := (hg_meas.neg).ereal_toENNReal
  have hgap_meas : Measurable (fun ω ↦ (g ω - f ω).toENNReal) := (hg_meas.sub hf.1).ereal_toENNReal
  have hg_neg_fin : ∫⁻ ω, (-g ω).toENNReal ∂μ ≠ ∞ := by
    -- The negative part of `g` is controlled by the negative part of the integrable lower bound `f`.
    refine ne_top_of_le_ne_top
      (by simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_neg_toENNReal.ne) ?_
    exact lintegral_mono_ae (hfg.mono fun ω hω ↦ _root_.EReal.toENNReal_le_toENNReal <| by
      simpa using _root_.EReal.neg_le_neg_iff.2 hω)
  have h_balance_ae :
      (fun ω ↦ (g ω).toENNReal + (-f ω).toENNReal) =ᵐ[μ]
        fun ω ↦ (g ω - f ω).toENNReal + ((f ω).toENNReal + (-g ω).toENNReal) := by
    -- The pointwise balance identity is valid wherever the lower bound `f ≤ g` holds.
    exact hfg.mono fun ω hω ↦ gap_balance (x := f ω) (y := g ω) hω
  have h_balance_int :
      (∫⁻ ω, (g ω).toENNReal ∂μ) + ∫⁻ ω, (-f ω).toENNReal ∂μ =
        (∫⁻ ω, (g ω - f ω).toENNReal ∂μ) +
          ((∫⁻ ω, (f ω).toENNReal ∂μ) + ∫⁻ ω, (-g ω).toENNReal ∂μ) := by
    -- Integrate the pointwise balance identity and separate the resulting nonnegative sums.
    calc
      (∫⁻ ω, (g ω).toENNReal ∂μ) + ∫⁻ ω, (-f ω).toENNReal ∂μ
          = ∫⁻ ω, (g ω).toENNReal + (-f ω).toENNReal ∂μ := by
              symm
              exact lintegral_add_right _ hf_neg_meas
      _ = ∫⁻ ω, (g ω - f ω).toENNReal + ((f ω).toENNReal + (-g ω).toENNReal) ∂μ := by
            exact lintegral_congr_ae h_balance_ae
      _ = (∫⁻ ω, (g ω - f ω).toENNReal ∂μ) +
            ∫⁻ ω, (f ω).toENNReal + (-g ω).toENNReal ∂μ := by
            exact lintegral_add_left hgap_meas _
      _ = (∫⁻ ω, (g ω - f ω).toENNReal ∂μ) +
            ((∫⁻ ω, (f ω).toENNReal ∂μ) + ∫⁻ ω, (-g ω).toENNReal ∂μ) := by
            rw [lintegral_add_right _ hg_neg_meas]
  rw [integralOfDefined_def, integralOfDefined_def]
  have hC_ne_top : ∫⁻ ω, (-f ω).toENNReal ∂μ ≠ ∞ := by
    simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_neg_toENNReal.ne
  lift (∫⁻ ω, (-f ω).toENNReal ∂μ) to NNReal using hC_ne_top with c hc
  lift (∫⁻ ω, (-g ω).toENNReal ∂μ) to NNReal using hg_neg_fin with d hd
  have h_balance_EReal :
      ((∫⁻ ω, (g ω).toENNReal ∂μ : ENNReal) : EReal) + (c : ℝ) =
        ((∫⁻ ω, (g ω - f ω).toENNReal ∂μ : ENNReal) : EReal) +
          (((∫⁻ ω, (f ω).toENNReal ∂μ : ENNReal) : EReal) + (d : ℝ)) := by
    -- Coercing the ENNReal equality to EReal turns the finite negative-part integrals into real
    -- constants.
    simpa only [_root_.EReal.coe_ennreal_add, _root_.EReal.coe_nnreal_eq_coe_real c,
      _root_.EReal.coe_nnreal_eq_coe_real d] using
      congrArg (fun t : ENNReal => (t : EReal)) h_balance_int
  -- Move the finite negative-part constants to the right and recover the signed integral of `f`.
  calc
    (((∫⁻ ω, (g ω).toENNReal ∂μ : ENNReal) : EReal) - (d : ℝ))
        = ((((∫⁻ ω, (g ω).toENNReal ∂μ : ENNReal) : EReal) + (c : ℝ)) - ((d : ℝ) + (c : ℝ))) := by
            simpa using ereal_sub_shift
              (((∫⁻ ω, (g ω).toENNReal ∂μ : ENNReal) : EReal)) (c : ℝ) (d : ℝ)
    _ = (((∫⁻ ω, (g ω - f ω).toENNReal ∂μ : ENNReal) : EReal) +
          ((((∫⁻ ω, (f ω).toENNReal ∂μ : ENNReal) : EReal) + (d : ℝ))) - ((d : ℝ) + (c : ℝ))) := by
            rw [h_balance_EReal]
    _ = (((∫⁻ ω, (g ω - f ω).toENNReal ∂μ : ENNReal) : EReal) +
          ((((∫⁻ ω, (f ω).toENNReal ∂μ : ENNReal) : EReal) - (c : ℝ)))) := by
            rw [add_sub_assoc, ereal_sub_shift_right]
    _ = ((((∫⁻ ω, (f ω).toENNReal ∂μ : ENNReal) : EReal) - (c : ℝ)) +
          (((∫⁻ ω, (g ω - f ω).toENNReal ∂μ : ENNReal) : EReal))) := by
            rw [add_comm]

-- Proof sketch: subtract the integrable lower bound `f` to reduce to the nonnegative sequence
-- `fSeq n - f`, apply mathlib's nonnegative Fatou lemma to the measurable positive parts, and then
-- translate the resulting inequality back through the textbook definition of the extended-real
-- integral as the difference of the lower integrals of the positive and negative parts.
/-- Fatou's lemma for extended-real integrals. If `f ∈ ℒ¹(μ)` and each measurable
`f_n` is bounded below almost everywhere by `f`, then the signed extended-real integral of the
pointwise `liminf` is at most the `liminf` of the corresponding extended-real integrals of
`f_n`. -/
theorem integralOfDefined_liminf_le
    (μ : Measure Ω) {f : Ω → EReal} {fSeq : ℕ → Ω → EReal}
    (hf : Integrable f μ)
    (hfSeq_meas : ∀ n, Measurable (fSeq n)) (h_lower : ∀ n, f ≤ᵐ[μ] fSeq n) :
    integralOfDefined (fun ω ↦ liminf (fun n ↦ fSeq n ω) atTop) μ
        (integralDefined_liminf μ hf hfSeq_meas h_lower) ≤
      liminf
        (fun n ↦ integralOfDefined (fSeq n) μ
          (integralDefined_of_ae_le hf (hfSeq_meas n) (h_lower n)))
        atTop := by
  let gap : ℕ → Ω → ENNReal := fun n ω ↦ (fSeq n ω - f ω).toENNReal
  let limf : Ω → EReal := fun ω ↦ liminf (fun n ↦ fSeq n ω) atTop
  have hgap_meas : ∀ n, Measurable (gap n) := by
    -- Each gap is measurable because it is the `toENNReal` of a measurable `EReal` difference.
    intro n
    exact (hfSeq_meas n).sub hf.1 |>.ereal_toENNReal
  have hfatou_gap := MeasureTheory.lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ)) hgap_meas
  have hgap_liminf :
      ∫⁻ ω, liminf (fun n ↦ gap n ω) atTop ∂μ =
        ∫⁻ ω, (limf ω - f ω).toENNReal ∂μ := by
    -- The gap sequence has the expected pointwise liminf almost everywhere.
    refine lintegral_congr_ae ?_
    exact liminf_gap_toENNReal_ae μ hf h_lower
  have hlim_lower : f ≤ᵐ[μ] limf := ae_le_liminf_of_forall_ae_le μ h_lower
  have hlim_bridge :
      integralOfDefined limf μ (integralDefined_liminf μ hf hfSeq_meas h_lower) =
        integralOfDefined f μ hf.defined + ((∫⁻ ω, (limf ω - f ω).toENNReal ∂μ) : EReal) := by
    -- Rewrite the integral of the liminf as the integral of the lower bound plus the nonnegative
    -- gap above that lower bound.
    simpa [limf] using
      integralOfDefined_eq_add_lintegral_sub_of_ae_le μ hf (Measurable.liminf hfSeq_meas) hlim_lower
  have hseq_bridge :
      ∀ n,
        integralOfDefined (fSeq n) μ (integralDefined_of_ae_le hf (hfSeq_meas n) (h_lower n)) =
          integralOfDefined f μ hf.defined + ((∫⁻ ω, gap n ω ∂μ) : EReal) := by
    -- Each sequence term has the same lower-bound-plus-gap decomposition.
    intro n
    simpa [gap] using
      integralOfDefined_eq_add_lintegral_sub_of_ae_le μ hf (hfSeq_meas n) (h_lower n)
  have hpos_fin : ∫⁻ ω, (f ω).toENNReal ∂μ ≠ ∞ := by
    simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_toENNReal.ne
  have hneg_fin : ∫⁻ ω, (-f ω).toENNReal ∂μ ≠ ∞ := by
    simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral_neg_toENNReal.ne
  lift (∫⁻ ω, (f ω).toENNReal ∂μ) to NNReal using hpos_fin with p hp
  lift (∫⁻ ω, (-f ω).toENNReal ∂μ) to NNReal using hneg_fin with q hq
  have hf_const :
      integralOfDefined f μ hf.defined = (((p : ℝ) - (q : ℝ)) : EReal) := by
    -- Integrability makes both positive and negative parts finite, so the signed integral is a
    -- genuine real constant.
    rw [integralOfDefined_def, ← hp, ← hq]
    rfl
  have hconst_liminf (c : ℝ) (a : ℕ → ENNReal) :
      liminf (fun n ↦ (c : EReal) + ((a n : ENNReal) : EReal)) atTop =
        (c : EReal) + ((liminf a atTop : ENNReal) : EReal) := by
    -- First move `liminf` across addition of the finite real constant, then across the coercion
    -- `ENNReal → EReal`.
    rw [liminf_const_add_real_ereal]
    rw [coe_ereal_liminf_ennreal]
  have hseq_bridge_const :
      ∀ n,
        ((((p : ℝ) - (q : ℝ)) : EReal) + ((∫⁻ ω, gap n ω ∂μ : ENNReal) : EReal)) =
          integralOfDefined (fSeq n) μ
            (integralDefined_of_ae_le hf (hfSeq_meas n) (h_lower n)) := by
    -- Rewrite the fixed lower-bound integral to the explicit finite real constant once and for all.
    intro n
    simpa only [hf_const] using (hseq_bridge n).symm
  -- Put the liminf integral into the lower-bound-plus-gap form.
  have hfatou_gap_EReal :
      ((∫⁻ ω, liminf (fun n ↦ gap n ω) atTop ∂μ : ENNReal) : EReal) ≤
        ((liminf (fun n ↦ ∫⁻ ω, gap n ω ∂μ) atTop : ENNReal) : EReal) := by
    exact_mod_cast hfatou_gap
  calc
    integralOfDefined limf μ (integralDefined_liminf μ hf hfSeq_meas h_lower)
        = (((p : ℝ) - (q : ℝ)) : EReal) +
            ((∫⁻ ω, (limf ω - f ω).toENNReal ∂μ : ENNReal) : EReal) := by
              rw [hlim_bridge, hf_const]
    _ = (((p : ℝ) - (q : ℝ)) : EReal) +
          ((∫⁻ ω, liminf (fun n ↦ gap n ω) atTop ∂μ : ENNReal) : EReal) := by
            rw [hgap_liminf]
    _ ≤ (((p : ℝ) - (q : ℝ)) : EReal) +
          ((liminf (fun n ↦ ∫⁻ ω, gap n ω ∂μ) atTop : ENNReal) : EReal) := by
            -- Apply the nonnegative Fatou inequality to the gap sequence and add back the finite
            -- lower-bound integral.
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right hfatou_gap_EReal ((((p : ℝ) - (q : ℝ)) : EReal))
    _ = liminf
          (fun n ↦ (((p : ℝ) - (q : ℝ)) : EReal) +
            ((∫⁻ ω, gap n ω ∂μ : ENNReal) : EReal)) atTop := by
              symm
              exact hconst_liminf (((p : ℝ) - (q : ℝ))) (fun n ↦ ∫⁻ ω, gap n ω ∂μ)
    _ = liminf
          (fun n ↦ integralOfDefined (fSeq n) μ
            (integralDefined_of_ae_le hf (hfSeq_meas n) (h_lower n))) atTop := by
              exact Filter.liminf_congr <|
                Filter.Eventually.of_forall hseq_bridge_const

end MeasureTheory.EReal

namespace MeasureTheory

/-- If an integrable real function `g` is almost everywhere below a real function `f`,
the negative part of `f` has finite lower integral, and the difference of its positive and
negative lower integrals in `EReal` is at least the Bochner integral of `g`. -/
theorem Integrable.integral_le_ereal_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hg : Integrable g μ) (hgf : ∀ᵐ ω ∂μ, g ω ≤ f ω) :
    (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) < ⊤ ∧
      ((∫ ω, g ω ∂μ : ℝ) : _root_.EReal) ≤
        ((∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) : _root_.EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) : _root_.EReal) := by
  have hg_pos_fin : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) < ⊤ :=
    (lintegral_mono fun ω ↦ Real.ofReal_le_enorm (g ω)).trans_lt
      (hasFiniteIntegral_iff_enorm.mp hg.hasFiniteIntegral)
  have hg_neg_fin : (∫⁻ ω, ENNReal.ofReal (-g ω) ∂μ) < ⊤ :=
    (lintegral_mono fun ω ↦ Real.ofReal_le_enorm (-g ω)).trans_lt
      (hasFiniteIntegral_iff_enorm.mp hg.neg.hasFiniteIntegral)
  have hpos : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
    lintegral_mono_ae (hgf.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hneg : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (-g ω) ∂μ :=
    lintegral_mono_ae (hgf.mono fun _ h ↦ ENNReal.ofReal_le_ofReal (neg_le_neg h))
  refine ⟨hneg.trans_lt hg_neg_fin, ?_⟩
  -- The signed lower integrals of the minorant recover its ordinary integral.
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, _root_.EReal.coe_sub,
    _root_.EReal.coe_ennreal_toReal hg_pos_fin.ne, _root_.EReal.coe_ennreal_toReal hg_neg_fin.ne]
  exact _root_.EReal.sub_le_sub (_root_.EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (_root_.EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

section RealMonotoneLimit

open Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ZSeq : ℕ → Ω → ℝ} {Z : Ω → ℝ}

/-- The negative part of the almost-everywhere limit of an almost-everywhere increasing
sequence of integrable real functions has finite lower integral, since the limit lies
above the first term almost everywhere. -/
private theorem lintegral_neg_limit_lt_top_of_monotone_limit
    (hZSeq_int : ∀ n, Integrable (ZSeq n) μ)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ ZSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ZSeq n ω) atTop (𝓝 (Z ω))) :
    ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ < ⊤ := by
  have h_le_limit : ZSeq 0 ≤ᵐ[μ] Z := by
    filter_upwards [h_mono, h_tendsto] with ω hω_mono hω_tendsto
    exact Monotone.ge_of_tendsto hω_mono hω_tendsto 0
  exact ((hZSeq_int 0).integral_le_ereal_of_ae_le h_le_limit).1

/-- If a sequence of integrable real functions increases almost everywhere and converges
almost everywhere to a real function, its Bochner integrals converge in `EReal` to the
difference of the lower integrals of the positive and negative parts of the limit. -/
theorem tendsto_coe_integral_of_ae_monotone
    (hZSeq_int : ∀ n, Integrable (ZSeq n) μ)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ ZSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ZSeq n ω) atTop (𝓝 (Z ω))) :
    Tendsto
      (fun n ↦ ((∫ ω, ZSeq n ω ∂μ : ℝ) : EReal))
      atTop
      (𝓝
        (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : EReal))) := by
  have hpos :
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (ZSeq n ω) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro n
      exact (hZSeq_int n).1.aemeasurable.ennreal_ofReal
    · exact h_mono.mono fun ω hω ↦
        fun i j hij ↦ ENNReal.ofReal_le_ofReal (hω hij)
    · exact h_tendsto.mono fun ω hω ↦
        (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hneg :
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (-ZSeq n ω) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone ?_ ?_ ?_ ?_
    · intro n
      exact (hZSeq_int n).neg.1.aemeasurable.ennreal_ofReal
    · exact h_mono.mono fun ω hω ↦
        fun i j hij ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hω hij))
    · exact ne_of_lt <|
        (lintegral_mono fun ω ↦ Real.ofReal_le_enorm (-ZSeq 0 ω)).trans_lt
          (hasFiniteIntegral_iff_enorm.mp (hZSeq_int 0).neg.hasFiniteIntegral)
    · exact h_tendsto.mono fun ω hω ↦
        (ENNReal.continuous_ofReal.tendsto _).comp (Filter.Tendsto.neg hω)
  have hneg_limit_ne_top : ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ ≠ ⊤ :=
    (lintegral_neg_limit_lt_top_of_monotone_limit hZSeq_int h_mono h_tendsto).ne
  have hpos_ereal :
      Tendsto (fun n ↦ ((∫⁻ ω, ENNReal.ofReal (ZSeq n ω) ∂μ) : EReal)) atTop
        (𝓝 (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) : EReal))) := by
    simpa using EReal.tendsto_coe_ennreal.2 hpos
  have hneg_ereal :
      Tendsto (fun n ↦ ((∫⁻ ω, ENNReal.ofReal (-ZSeq n ω) ∂μ) : EReal)) atTop
        (𝓝 (((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : EReal))) := by
    simpa using EReal.tendsto_coe_ennreal.2 hneg
  have hneg_ereal_neg :
      Tendsto
        (fun n ↦ -(((∫⁻ ω, ENNReal.ofReal (-ZSeq n ω) ∂μ) : EReal))) atTop
        (𝓝 (-(((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : EReal)))) := by
    exact Filter.Tendsto.neg hneg_ereal
  have hterm :
      (fun n ↦ ((∫ ω, ZSeq n ω ∂μ : ℝ) : EReal)) =
        fun n ↦
          (((∫⁻ ω, ENNReal.ofReal (ZSeq n ω) ∂μ) : EReal) -
            ((∫⁻ ω, ENNReal.ofReal (-ZSeq n ω) ∂μ) : EReal)) := by
    funext n
    have hpos_ne_top : ∫⁻ ω, ENNReal.ofReal (ZSeq n ω) ∂μ ≠ ⊤ :=
      ne_of_lt <| (lintegral_mono fun ω ↦ Real.ofReal_le_enorm (ZSeq n ω)).trans_lt
        (hasFiniteIntegral_iff_enorm.mp (hZSeq_int n).hasFiniteIntegral)
    have hneg_ne_top : ∫⁻ ω, ENNReal.ofReal (-ZSeq n ω) ∂μ ≠ ⊤ :=
      ne_of_lt <| (lintegral_mono fun ω ↦ Real.ofReal_le_enorm (-ZSeq n ω)).trans_lt
        (hasFiniteIntegral_iff_enorm.mp (hZSeq_int n).neg.hasFiniteIntegral)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hZSeq_int n), EReal.coe_sub,
      EReal.coe_ennreal_toReal hpos_ne_top, EReal.coe_ennreal_toReal hneg_ne_top]
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) : EReal),
        -((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : EReal)) :=
    EReal.continuousAt_add
      (Or.inr fun h ↦ hneg_limit_ne_top (EReal.coe_ennreal_eq_top_iff.mp (EReal.neg_eq_bot_iff.mp h)))
      (Or.inl (EReal.coe_ennreal_ne_bot _))
  rw [hterm]
  simp only [sub_eq_add_neg]
  exact hcont.tendsto.comp (hpos_ereal.prodMk_nhds hneg_ereal_neg)

/-- For the almost-everywhere limit of an almost-everywhere increasing sequence of
integrable real functions, the difference of the positive and negative lower integrals
in `EReal` is unequal to `-∞`. It may be `+∞`. -/
theorem lintegral_pos_sub_neg_ne_bot_of_ae_monotone
    (hZSeq_int : ∀ n, Integrable (ZSeq n) μ)
    (h_mono : ∀ᵐ ω ∂μ, Monotone fun n ↦ ZSeq n ω)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ZSeq n ω) atTop (𝓝 (Z ω))) :
    (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : EReal)) ≠ ⊥ := by
  have hneg_lt_top : ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ < ⊤ :=
    lintegral_neg_limit_lt_top_of_monotone_limit hZSeq_int h_mono h_tendsto
  have hpos_ne_bot : (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) : ENNReal) : EReal) ≠ ⊥ :=
    EReal.coe_ennreal_ne_bot _
  have hneg_ne_top : (((∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ) : ENNReal) : EReal) ≠ ⊤ := by
    intro h_top
    exact hneg_lt_top.ne (EReal.coe_ennreal_eq_top_iff.1 h_top)
  intro h_bot
  rw [sub_eq_add_neg, EReal.add_eq_bot_iff] at h_bot
  rcases h_bot with h_bot | h_bot
  · exact hpos_ne_bot h_bot
  · exact hneg_ne_top ((EReal.neg_eq_bot_iff.1 h_bot))

end RealMonotoneLimit

end MeasureTheory
