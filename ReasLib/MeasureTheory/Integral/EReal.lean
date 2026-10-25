/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Data.EReal.Abs
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn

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

end MeasureTheory.EReal
