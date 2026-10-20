import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section03
import ReasLib.Data.EReal.Abs
import ReasLib.MeasureTheory.Integral.EReal
import ReasLib.MeasureTheory.Integral.PointwiseConvergence
import ReasLib.MeasureTheory.Integral.UpperLower
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dcaefcb80f3a6d8cf170f8b7

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap08
section Section03

                                                                                        
                                                                           

def recovered_0 {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : Ω → EReal) : Prop :=
  MeasurableSet Ω ∧
    Measurable f ∧
      (∫⁻ x, (f x).abs ∂(MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤

                                                                                          
                                                     

example : @recovered_0 = (by first | exact @_root_.MeasureTheory.EReal.IsAbsolutelyIntegrableOn | (apply _root_.MeasureTheory.EReal.IsAbsolutelyIntegrableOn <;> assumption) | (intros; apply _root_.MeasureTheory.EReal.IsAbsolutelyIntegrableOn <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsAbsolutelyIntegrableOn {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : Ω → EReal) : Prop :=
  MeasurableSet Ω ∧
    Measurable f ∧
      (∫⁻ x, (f x).abs ∂(MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤

                                                                                          
                                                     

def recovered_1 {α : Type*} (f : α → ℝ) : (α → ℝ) × (α → ℝ) :=
  (fun x => max (f x) 0, fun x => -min (f x) 0)

                                                                                  

example : @recovered_1 = (by first | exact @_root_.positiveNegativeParts | (apply _root_.positiveNegativeParts <;> assumption) | (intros; apply _root_.positiveNegativeParts <;> assumption)) := rfl
#print axioms recovered_1
abbrev positiveNegativeParts {α : Type*} (f : α → ℝ) : (α → ℝ) × (α → ℝ) :=
  (fun x => max (f x) 0, fun x => -min (f x) 0)

                                                                                  

lemma recovered_2
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ max (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_posPart_nonneg
  | exact _root_.helperForProposition_8_9_posPart_nonneg (α := α) (f := f) (x := x)
  | solve | apply _root_.helperForProposition_8_9_posPart_nonneg <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_9_posPart_nonneg <;> assumption

#print axioms recovered_2
alias «helperForProposition_8_9_posPart_nonneg» := recovered_2

lemma recovered_3
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ -min (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_negPart_nonneg
  | exact _root_.helperForProposition_8_9_negPart_nonneg (α := α) (f := f) (x := x)
  | solve | apply _root_.helperForProposition_8_9_negPart_nonneg <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_9_negPart_nonneg <;> assumption

#print axioms recovered_3
alias «helperForProposition_8_9_negPart_nonneg» := recovered_3

lemma recovered_4
    {α : Type*} (f : α → ℝ) (x : α) :
    f x = max (f x) 0 - (-min (f x) 0) := by
  first
  | exact _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise
  | exact _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise (α := α) (f := f) (x := x)
  | solve | apply _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise <;> assumption

#print axioms recovered_4
alias «helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise» := recovered_4

lemma recovered_5
    {α : Type*} (f : α → ℝ) (x : α) :
    |f x| = max (f x) 0 + -min (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise
  | exact _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise (α := α) (f := f) (x := x)
  | solve | apply _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise <;> assumption

#print axioms recovered_5
alias «helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise» := recovered_5

theorem recovered_6
    {α : Type*} (f : α → ℝ) :
    (∀ x : α, 0 ≤ max (f x) 0) ∧
      (∀ x : α, 0 ≤ -min (f x) 0) ∧
      (∀ x : α, f x = max (f x) 0 - (-min (f x) 0)) ∧
      (∀ x : α, |f x| = max (f x) 0 + -min (f x) 0) := by
  first
  | exact _root_.proposition_8_9
  | exact _root_.proposition_8_9 (α := α) (f := f)
  | solve | apply _root_.proposition_8_9 <;> assumption
  | solve | symm; apply _root_.proposition_8_9 <;> assumption

#print axioms recovered_6
alias «proposition_8_9» := recovered_6

noncomputable def recovered_7 {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (f x) 0

                                                                                 

example : @recovered_7 = (by first | exact @_root_.EReal.positivePart | (apply _root_.EReal.positivePart <;> assumption) | (intros; apply _root_.EReal.positivePart <;> assumption)) := rfl
#print axioms recovered_7
noncomputable abbrev erealPositivePart {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (f x) 0

                                                                                 

noncomputable def recovered_8 {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (-f x) 0

                                                                                 
                     

example : @recovered_8 = (by first | exact @_root_.EReal.negativePart | (apply _root_.EReal.negativePart <;> assumption) | (intros; apply _root_.EReal.negativePart <;> assumption)) := rfl
#print axioms recovered_8
noncomputable abbrev erealNegativePart {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (-f x) 0

                                                                                 
                     

def recovered_9 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) : Prop :=
  (∫⁻ x, EReal.abs (f x) ∂ μ) < ⊤

                                                                              
                                                                       
                                 

example : @recovered_9 = (by first | exact @_root_.MeasureTheory.EReal.HasFiniteAbsIntegral | (apply _root_.MeasureTheory.EReal.HasFiniteAbsIntegral <;> assumption) | (intros; apply _root_.MeasureTheory.EReal.HasFiniteAbsIntegral <;> assumption)) := rfl
#print axioms recovered_9
abbrev HasFiniteAbsIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) : Prop :=
  (∫⁻ x, EReal.abs (f x) ∂ μ) < ⊤

                                                                              
                                                                       
                                 

noncomputable def recovered_10 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : HasFiniteAbsIntegral μ f) : EReal :=
  (fun (_ : Measurable f) (_ : HasFiniteAbsIntegral μ f) =>
    ((∫⁻ x, (erealPositivePart f x).toENNReal ∂ μ) : EReal) -
      ((∫⁻ x, (erealNegativePart f x).toENNReal ∂ μ) : EReal)) hf_measurable hf_abs

                                                                                  
                                                                   

example : @recovered_10 = (by first | exact @_root_.MeasureTheory.EReal.integral | (apply _root_.MeasureTheory.EReal.integral <;> assumption) | (intros; apply _root_.MeasureTheory.EReal.integral <;> assumption)) := rfl
#print axioms recovered_10
noncomputable abbrev lebesgueIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : HasFiniteAbsIntegral μ f) : EReal :=
  (fun (_ : Measurable f) (_ : HasFiniteAbsIntegral μ f) =>
    ((∫⁻ x, (erealPositivePart f x).toENNReal ∂ μ) : EReal) -
      ((∫⁻ x, (erealNegativePart f x).toENNReal ∂ μ) : EReal)) hf_measurable hf_abs

                                                                                  
                                                                   

theorem recovered_11
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (_hg : MeasureTheory.Integrable g μ)
    (c : ℝ) :
    MeasureTheory.Integrable (fun x => c * f x) μ ∧
      (∫ x, c * f x ∂ μ) = c * ∫ x, f x ∂ μ := by
  first
  | exact _root_.proposition_8_10_1
  | exact _root_.proposition_8_10_1 (Ω := Ω) (μ := μ) (f := f) (g := g) (hf := hf) (_hg := _hg) (c := c)
  | solve | apply _root_.proposition_8_10_1 <;> assumption
  | solve | symm; apply _root_.proposition_8_10_1 <;> assumption

#print axioms recovered_11
alias «proposition_8_10_1» := recovered_11

theorem recovered_12
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun x => f x + g x) μ ∧
      (∫ x, (f x + g x) ∂ μ) = (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_2
  | exact _root_.proposition_8_10_2 (Ω := Ω) (μ := μ) (f := f) (g := g) (hf := hf) (hg := hg)
  | solve | apply _root_.proposition_8_10_2 <;> assumption
  | solve | symm; apply _root_.proposition_8_10_2 <;> assumption

#print axioms recovered_12
alias «proposition_8_10_2» := recovered_12

theorem recovered_13
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : ∀ x : Ω, f x ≤ g x) :
    (∫ x, f x ∂ μ) ≤ (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_3
  | exact _root_.proposition_8_10_3 (Ω := Ω) (μ := μ) (f := f) (g := g) (hf := hf) (hg := hg) (hfg := hfg)
  | solve | apply _root_.proposition_8_10_3 <;> assumption
  | solve | symm; apply _root_.proposition_8_10_3 <;> assumption

#print axioms recovered_13
alias «proposition_8_10_3» := recovered_13

theorem recovered_14
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : f =ᵐ[μ] g) :
    (∫ x, f x ∂ μ) = (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_4
  | exact _root_.proposition_8_10_4 (Ω := Ω) (μ := μ) (f := f) (g := g) (hf := hf) (hg := hg) (hfg := hfg)
  | solve | apply _root_.proposition_8_10_4 <;> assumption
  | solve | symm; apply _root_.proposition_8_10_4 <;> assumption

#print axioms recovered_14
alias «proposition_8_10_4» := recovered_14

lemma recovered_15
    {Ω : Type*} [MeasurableSpace Ω]
    (fSeq : ℕ → Ω → EReal) (f : Ω → EReal)
    (h_measurable : ∀ n : ℕ, Measurable (fSeq n))
    (h_tendsto : ∀ x : Ω, Filter.Tendsto (fun n : ℕ => fSeq n x) Filter.atTop (nhds (f x))) :
    Measurable f := by
  refine measurable_of_tendsto_metrizable h_measurable ?_
  rw [tendsto_pi_nhds]
  intro x
  exact h_tendsto x
#print axioms recovered_15
alias «helperForTheorem_8_5_measurableLimitFromPointwiseTendsto» := recovered_15

lemma recovered_16
    (z : EReal) :
    (max z 0).toENNReal ≤ EReal.abs z := by
  first
  | exact _root_.EReal.positivePart_toENNReal_le_abs
  | exact _root_.EReal.positivePart_toENNReal_le_abs (z := z)
  | solve | apply _root_.EReal.positivePart_toENNReal_le_abs <;> assumption
  | solve | symm; apply _root_.EReal.positivePart_toENNReal_le_abs <;> assumption

#print axioms recovered_16
alias «helperForTheorem_8_5_posPartToENNReal_le_abs» := recovered_16

lemma recovered_17
    (z : EReal) :
    (max (-z) 0).toENNReal ≤ EReal.abs z := by
  first
  | exact _root_.EReal.negativePart_toENNReal_le_abs
  | exact _root_.EReal.negativePart_toENNReal_le_abs (z := z)
  | solve | apply _root_.EReal.negativePart_toENNReal_le_abs <;> assumption
  | solve | symm; apply _root_.EReal.negativePart_toENNReal_le_abs <;> assumption

#print axioms recovered_17
alias «helperForTheorem_8_5_negPartToENNReal_le_abs» := recovered_17

lemma recovered_18
    (z : EReal) :
    EReal.abs z = (max z 0).toENNReal + (max (-z) 0).toENNReal := by
  first
  | exact _root_.EReal.abs_eq_positivePart_add_negativePart
  | exact _root_.EReal.abs_eq_positivePart_add_negativePart (z := z)
  | solve | apply _root_.EReal.abs_eq_positivePart_add_negativePart <;> assumption
  | solve | symm; apply _root_.EReal.abs_eq_positivePart_add_negativePart <;> assumption

#print axioms recovered_18
alias «helperForTheorem_8_5_abs_eq_posPartAddNegPart» := recovered_18

lemma recovered_19
    (z : EReal) :
    EReal.abs z ≤ (max z 0).toENNReal + (max (-z) 0).toENNReal := by
  exact le_of_eq (helperForTheorem_8_5_abs_eq_posPartAddNegPart z)
#print axioms recovered_19
alias «helperForTheorem_8_5_abs_le_posPartAddNegPart» := recovered_19

lemma recovered_20
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g : Ω → EReal) (F : Ω → ENNReal)
    (hF_integrable : (∫⁻ x, F x ∂μ) < ⊤)
    (h_dom : ∀ x : Ω, EReal.abs (g x) ≤ (F x : EReal)) :
    HasFiniteAbsIntegral μ g := by
  have h_dom' : ∀ x : Ω, EReal.abs (g x) ≤ F x := by
    intro x
    exact_mod_cast h_dom x
  exact lt_of_le_of_lt (MeasureTheory.lintegral_mono h_dom') hF_integrable
#print axioms recovered_20
alias «helperForTheorem_8_5_hasFiniteAbsIntegral_of_domination» := recovered_20

theorem recovered_21
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω)
    (fSeq : ℕ → Ω → EReal) (f : Ω → EReal)
    (h_measurable : ∀ n : ℕ, Measurable (fSeq n))
    (h_tendsto : ∀ x : Ω, Filter.Tendsto (fun n : ℕ => fSeq n x) Filter.atTop (nhds (f x)))
    (F : Ω → ENNReal) (hF_measurable : Measurable F)
    (hF_integrable :
      (∫⁻ x, F x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤)
    (h_dom : ∀ n : ℕ, ∀ x : Ω, EReal.abs (fSeq n x) ≤ (F x : EReal)) :
    ∃ (hf_measurable : Measurable f)
      (hf_abs :
        HasFiniteAbsIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) f)
      (hfSeq_abs : ∀ n : ℕ,
        HasFiniteAbsIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) (fSeq n)),
      Filter.Tendsto
        (fun n : ℕ =>
          lebesgueIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
            (fSeq n) (h_measurable n) (hfSeq_abs n))
        Filter.atTop
        (nhds (lebesgueIntegral (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
          f hf_measurable hf_abs)) := by
  let _ := hΩ
  let _ := hF_measurable
  let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  let posPart : (Ω → EReal) → Ω → ENNReal := fun g x => (max (g x) 0).toENNReal
  let negPart : (Ω → EReal) → Ω → ENNReal := fun g x => (max (-g x) 0).toENNReal
  have hf_measurable : Measurable f :=
    helperForTheorem_8_5_measurableLimitFromPointwiseTendsto fSeq f h_measurable h_tendsto
  have hfSeq_abs : ∀ n : ℕ, HasFiniteAbsIntegral μ (fSeq n) := by
    intro n
    refine helperForTheorem_8_5_hasFiniteAbsIntegral_of_domination μ (fSeq n) F hF_integrable ?_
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
    exact (helperForTheorem_8_5_posPartToENNReal_le_abs (fSeq n x)).trans hdomCast
  have h_neg_bound_pointwise : ∀ n : ℕ, ∀ x : Ω, negPart (fSeq n) x ≤ F x := by
    intro n x
    change (max (-fSeq n x) 0).toENNReal ≤ F x
    have hdomCast : EReal.abs (fSeq n x) ≤ F x := by
      exact_mod_cast h_dom n x
    exact (helperForTheorem_8_5_negPartToENNReal_le_abs (fSeq n x)).trans hdomCast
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
    exact helperForTheorem_8_5_abs_le_posPartAddNegPart (f x)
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
  simpa [lebesgueIntegral, erealPositivePart, erealNegativePart, μ, posPart, negPart] using
    h_integral_tendsto_ereal
#print axioms recovered_21
alias «lebesgue_dominated_convergence_on_subtype» := recovered_21

noncomputable def recovered_22 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) : EReal × EReal :=
  let _ : MeasurableSet Ω := hΩ
  let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  (sInf {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)},
    sSup {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)})

                                                                                              
                                                         

example : @recovered_22 = (by first | exact @_root_.upperLowerLebesgueIntegralsOn | (apply _root_.upperLowerLebesgueIntegralsOn <;> assumption) | (intros; apply _root_.upperLowerLebesgueIntegralsOn <;> assumption)) := rfl
#print axioms recovered_22
noncomputable abbrev upperLowerLebesgueIntegralsOn {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) : EReal × EReal :=
  let _ : MeasurableSet Ω := hΩ
  let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  (sInf {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)},
    sSup {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)})

                                                                                              
                                                         

lemma recovered_23
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : Ω → ℝ) (I : EReal) :
    (I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∀ x : Ω, (-f x) ≤ g x) ∧
      J = (∫ x, g x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) : ℝ)}) ↔
    (-I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∀ x : Ω, g x ≤ f x) ∧
      J = (∫ x, g x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) : ℝ)}) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.upperCandidate_neg_iff_lowerCandidate")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.upperCandidate_neg_iff_lowerCandidate") (n := n) (Ω := Ω) (f := f) (I := I)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.upperCandidate_neg_iff_lowerCandidate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.upperCandidate_neg_iff_lowerCandidate") <;> assumption

#print axioms recovered_23
alias «helperForLemma_8_9_negUpperCandidate_iff_lowerCandidate» := recovered_23

lemma recovered_24
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : Ω → ℝ) (I : EReal) :
    (I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∀ x : Ω, g x ≤ (-f x)) ∧
      J = (∫ x, g x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) : ℝ)}) ↔
    (-I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∀ x : Ω, f x ≤ g x) ∧
      J = (∫ x, g x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) : ℝ)}) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.lowerCandidate_neg_iff_upperCandidate")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.lowerCandidate_neg_iff_upperCandidate") (n := n) (Ω := Ω) (f := f) (I := I)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.lowerCandidate_neg_iff_upperCandidate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.UpperLower.0.MeasureTheory.lowerCandidate_neg_iff_upperCandidate") <;> assumption

#print axioms recovered_24
alias «helperForLemma_8_9_negLowerCandidate_iff_upperCandidate» := recovered_24

lemma recovered_25
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) :
    (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 =
        -(upperLowerLebesgueIntegralsOn Ω hΩ f).2 ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 =
        -(upperLowerLebesgueIntegralsOn Ω hΩ f).1 := by
  first
  | exact _root_.MeasureTheory.upperLowerIntegrals_neg
  | exact _root_.MeasureTheory.upperLowerIntegrals_neg (n := n) (Ω := Ω) (hΩ := hΩ) (f := f)
  | solve | apply _root_.MeasureTheory.upperLowerIntegrals_neg <;> assumption
  | solve | symm; apply _root_.MeasureTheory.upperLowerIntegrals_neg <;> assumption

#print axioms recovered_25
alias «helperForLemma_8_9_upperLower_neg_components» := recovered_25

lemma recovered_26
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) (A : ℝ)
    (hUpper : (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal))
    (hLower : (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal)) :
    (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 = (-A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 = (-A : EReal) := by
  have hNeg :=
    helperForLemma_8_9_upperLower_neg_components Ω hΩ f
  rcases hNeg with ⟨hNegUpper, hNegLower⟩
  refine ⟨hUpper, hLower, ?_, ?_⟩
  · calc
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 =
          -(upperLowerLebesgueIntegralsOn Ω hΩ f).2 := hNegUpper
      _ = (-A : EReal) := by rw [hLower]
  · calc
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 =
          -(upperLowerLebesgueIntegralsOn Ω hΩ f).1 := hNegLower
      _ = (-A : EReal) := by rw [hUpper]
#print axioms recovered_26
alias «helperForLemma_8_9_finalize_from_component_equalities» := recovered_26

theorem recovered_27
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) (A : ℝ)
    (hUpper : (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal))
    (hLower : (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal)) :
    (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (upperLowerLebesgueIntegralsOn Ω hΩ f).2 ∧
      MeasureTheory.Integrable f
        (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      MeasureTheory.Integrable (fun x => |f x|)
        (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) ∧
      (∫ x, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) = A ∧
      (let Ωneg : Set (Fin n → ℝ) := (fun x => -x) ⁻¹' Ω
       let fneg : Ωneg → ℝ := fun x => f ⟨-x.1, x.2⟩
       (∫ x, fneg x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) = A) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 = (-A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 = (-A : EReal) := by
  first
  | exact _root_.lemma_8_9
  | exact _root_.lemma_8_9 (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (A := A) (hUpper := hUpper) (hLower := hLower)
  | solve | apply _root_.lemma_8_9 <;> assumption
  | solve | symm; apply _root_.lemma_8_9 <;> assumption

#print axioms recovered_27
alias «lemma_8_9» := recovered_27

theorem recovered_28
    (f g : ℝ → ℝ) (hf_measurable : Measurable f) (hg_measurable : Measurable g)
    (hf_integrable : MeasureTheory.Integrable f) (hg_integrable : MeasureTheory.Integrable g)
    (hfg_le : ∀ x : ℝ, f x ≤ g x)
    (h_integral_eq : (∫ x, f x) = ∫ x, g x) :
    f =ᵐ[MeasureTheory.volume] g := by
  first
  | exact _root_.ae_eq_of_integrable_le_and_integral_eq_on_real
  | exact _root_.ae_eq_of_integrable_le_and_integral_eq_on_real (f := f) (g := g) (hf_measurable := hf_measurable) (hg_measurable := hg_measurable) (hf_integrable := hf_integrable) (hg_integrable := hg_integrable) (hfg_le := hfg_le) (h_integral_eq := h_integral_eq)
  | solve | apply _root_.ae_eq_of_integrable_le_and_integral_eq_on_real <;> assumption
  | solve | symm; apply _root_.ae_eq_of_integrable_le_and_integral_eq_on_real <;> assumption

#print axioms recovered_28
alias «ae_eq_of_integrable_le_and_integral_eq_on_real» := recovered_28

theorem recovered_29 :
    let f : ℕ → ℝ → ℝ := fun n x =>
      Set.indicator (Set.Ico (n : ℝ) ((n : ℝ) + 1)) (fun _ => (1 : ℝ)) x -
        Set.indicator (Set.Ico ((n : ℝ) + 1) ((n : ℝ) + 2)) (fun _ => (1 : ℝ)) x
    let g : ℝ → ℝ := fun x => Set.indicator (Set.Ico (1 : ℝ) 2) (fun _ => (1 : ℝ)) x
    (∀ x : ℝ,
      Filter.Tendsto
        (fun N : ℕ => Finset.sum (Finset.range N) (fun n => f (n + 1) x))
        Filter.atTop
        (nhds (g x))) ∧
      (∫ x, (tsum (fun n : ℕ => f (n + 1) x)) ∂ MeasureTheory.volume) ≠
        tsum (fun n : ℕ => (∫ x, f (n + 1) x ∂ MeasureTheory.volume)) := by
  first
  | exact _root_.MeasureTheory.telescoping_indicator_series_counterexample
  | solve | apply _root_.MeasureTheory.telescoping_indicator_series_counterexample <;> assumption
  | solve | symm; apply _root_.MeasureTheory.telescoping_indicator_series_counterexample <;> assumption

#print axioms recovered_29
alias «proposition_8_12» := recovered_29
end Section03
end Chap08



end Recovery_F_dcaefcb80f3a6d8cf170f8b7
