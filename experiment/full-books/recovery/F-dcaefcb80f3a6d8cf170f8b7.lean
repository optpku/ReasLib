import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dcaefcb80f3a6d8cf170f8b7



section Chap08
section Section03

/-  Definition 8.8: let `Ω ⊆ ℝ^n` be measurable. A measurable function `f` is absolutely
integrable on `Ω` iff the Lebesgue integral over `Ω` of `|f|` is finite. -/

def recovered_0 {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : Ω → EReal) : Prop :=
  MeasurableSet Ω ∧
    Measurable f ∧
      (∫⁻ x, (f x).abs ∂(MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) < ⊤

/-  Definition 8.9: for a real-valued function `f`, define its positive and negative parts
by `f⁺ x = max (f x) 0` and `f⁻ x = -min (f x) 0`. -/

example : @recovered_0 = @_root_.IsAbsolutelyIntegrableOn := rfl
#print axioms recovered_0

def recovered_1 {α : Type*} (f : α → ℝ) : (α → ℝ) × (α → ℝ) :=
  (fun x => max (f x) 0, fun x => -min (f x) 0)

/-  Helper for Proposition 8.9: the positive part `max (f x) 0` is nonnegative. -/

example : @recovered_1 = @_root_.positiveNegativeParts := rfl
#print axioms recovered_1

lemma recovered_2
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ max (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_posPart_nonneg
  | solve | apply _root_.helperForProposition_8_9_posPart_nonneg <;> assumption

#print axioms recovered_2

lemma recovered_3
    {α : Type*} (f : α → ℝ) (x : α) :
    0 ≤ -min (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_negPart_nonneg
  | solve | apply _root_.helperForProposition_8_9_negPart_nonneg <;> assumption

#print axioms recovered_3

lemma recovered_4
    {α : Type*} (f : α → ℝ) (x : α) :
    f x = max (f x) 0 - (-min (f x) 0) := by
  first
  | exact _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise
  | solve | apply _root_.helperForProposition_8_9_self_eq_posPart_sub_negPart_pointwise <;> assumption

#print axioms recovered_4

lemma recovered_5
    {α : Type*} (f : α → ℝ) (x : α) :
    |f x| = max (f x) 0 + -min (f x) 0 := by
  first
  | exact _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise
  | solve | apply _root_.helperForProposition_8_9_abs_eq_posPart_add_negPart_pointwise <;> assumption

#print axioms recovered_5

theorem recovered_6
    {α : Type*} (f : α → ℝ) :
    (∀ x : α, 0 ≤ max (f x) 0) ∧
      (∀ x : α, 0 ≤ -min (f x) 0) ∧
      (∀ x : α, f x = max (f x) 0 - (-min (f x) 0)) ∧
      (∀ x : α, |f x| = max (f x) 0 + -min (f x) 0) := by
  first
  | exact _root_.proposition_8_9
  | solve | apply _root_.proposition_8_9 <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (f x) 0

/-  The negative part of an extended-real-valued function, `f⁻ = max (-f, 0)`. -/

example : @recovered_7 = @_root_.erealPositivePart := rfl
#print axioms recovered_7

noncomputable def recovered_8 {Ω : Type*} (f : Ω → EReal) : Ω → EReal :=
  fun x => max (-f x) 0

/-  Predicate asserting that an extended-real-valued function has finite absolute
Lebesgue integral. -/

example : @recovered_8 = @_root_.erealNegativePart := rfl
#print axioms recovered_8

def recovered_9 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) : Prop :=
  (∫⁻ x, EReal.abs (f x) ∂ μ) < ⊤

/-  Definition 8.10 (Lebesgue integral): for a measurable `f : Ω → EReal` with
`∫ |f| dμ < ∞`, define `f⁺ := max (f, 0)`, `f⁻ := max (-f, 0)`, and set
`∫ f dμ := ∫ f⁺ dμ - ∫ f⁻ dμ`. -/

example : @recovered_9 = @_root_.HasFiniteAbsIntegral := rfl
#print axioms recovered_9

noncomputable def recovered_10 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → EReal) (hf_measurable : Measurable f) (hf_abs : HasFiniteAbsIntegral μ f) : EReal :=
  (fun (_ : Measurable f) (_ : HasFiniteAbsIntegral μ f) =>
    ((∫⁻ x, (erealPositivePart f x).toENNReal ∂ μ) : EReal) -
      ((∫⁻ x, (erealNegativePart f x).toENNReal ∂ μ) : EReal)) hf_measurable hf_abs

/-  Proposition 8.10.1: if `f,g : Ω → ℝ` are absolutely integrable, then for every
`c : ℝ`, `cf` is absolutely integrable and `∫ cf dμ = c ∫ f dμ`. -/

example : @recovered_10 = @_root_.lebesgueIntegral := rfl
#print axioms recovered_10

theorem recovered_11
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (_hg : MeasureTheory.Integrable g μ)
    (c : ℝ) :
    MeasureTheory.Integrable (fun x => c * f x) μ ∧
      (∫ x, c * f x ∂ μ) = c * ∫ x, f x ∂ μ := by
  first
  | exact _root_.proposition_8_10_1
  | solve | apply _root_.proposition_8_10_1 <;> assumption

#print axioms recovered_11

theorem recovered_12
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun x => f x + g x) μ ∧
      (∫ x, (f x + g x) ∂ μ) = (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_2
  | solve | apply _root_.proposition_8_10_2 <;> assumption

#print axioms recovered_12

theorem recovered_13
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : ∀ x : Ω, f x ≤ g x) :
    (∫ x, f x ∂ μ) ≤ (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_3
  | solve | apply _root_.proposition_8_10_3 <;> assumption

#print axioms recovered_13

theorem recovered_14
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ) (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (hfg : f =ᵐ[μ] g) :
    (∫ x, f x ∂ μ) = (∫ x, g x ∂ μ) := by
  first
  | exact _root_.proposition_8_10_4
  | solve | apply _root_.proposition_8_10_4 <;> assumption

#print axioms recovered_14

lemma recovered_15
    {Ω : Type*} [MeasurableSpace Ω]
    (fSeq : ℕ → Ω → EReal) (f : Ω → EReal)
    (h_measurable : ∀ n : ℕ, Measurable (fSeq n))
    (h_tendsto : ∀ x : Ω, Filter.Tendsto (fun n : ℕ => fSeq n x) Filter.atTop (nhds (f x))) :
    Measurable f := by
  first
  | exact _root_.helperForTheorem_8_5_measurableLimitFromPointwiseTendsto
  | solve | apply _root_.helperForTheorem_8_5_measurableLimitFromPointwiseTendsto <;> assumption

#print axioms recovered_15

lemma recovered_16
    (z : EReal) :
    (max z 0).toENNReal ≤ EReal.abs z := by
  first
  | exact _root_.helperForTheorem_8_5_posPartToENNReal_le_abs
  | solve | apply _root_.helperForTheorem_8_5_posPartToENNReal_le_abs <;> assumption

#print axioms recovered_16

lemma recovered_17
    (z : EReal) :
    (max (-z) 0).toENNReal ≤ EReal.abs z := by
  first
  | exact _root_.helperForTheorem_8_5_negPartToENNReal_le_abs
  | solve | apply _root_.helperForTheorem_8_5_negPartToENNReal_le_abs <;> assumption

#print axioms recovered_17

lemma recovered_18
    (z : EReal) :
    EReal.abs z = (max z 0).toENNReal + (max (-z) 0).toENNReal := by
  first
  | exact _root_.helperForTheorem_8_5_abs_eq_posPartAddNegPart
  | solve | apply _root_.helperForTheorem_8_5_abs_eq_posPartAddNegPart <;> assumption

#print axioms recovered_18

lemma recovered_19
    (z : EReal) :
    EReal.abs z ≤ (max z 0).toENNReal + (max (-z) 0).toENNReal := by
  first
  | exact _root_.helperForTheorem_8_5_abs_le_posPartAddNegPart
  | solve | apply _root_.helperForTheorem_8_5_abs_le_posPartAddNegPart <;> assumption

#print axioms recovered_19

lemma recovered_20
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g : Ω → EReal) (F : Ω → ENNReal)
    (hF_integrable : (∫⁻ x, F x ∂μ) < ⊤)
    (h_dom : ∀ x : Ω, EReal.abs (g x) ≤ (F x : EReal)) :
    HasFiniteAbsIntegral μ g := by
  first
  | exact _root_.helperForTheorem_8_5_hasFiniteAbsIntegral_of_domination
  | solve | apply _root_.helperForTheorem_8_5_hasFiniteAbsIntegral_of_domination <;> assumption

#print axioms recovered_20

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
  first
  | exact _root_.lebesgue_dominated_convergence_on_subtype
  | solve | apply _root_.lebesgue_dominated_convergence_on_subtype <;> assumption

#print axioms recovered_21

noncomputable def recovered_22 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) : EReal × EReal :=
  let _ : MeasurableSet Ω := hΩ
  let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  (sInf {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)},
    sSup {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)})

/-  Helper for Lemma 8.9: upper-candidate membership for `-f` is equivalent to lower-candidate
membership for `f` after negating the candidate value. -/

example : @recovered_22 = @_root_.upperLowerLebesgueIntegralsOn := rfl
#print axioms recovered_22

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
  | exact _root_.helperForLemma_8_9_negUpperCandidate_iff_lowerCandidate
  | solve | apply _root_.helperForLemma_8_9_negUpperCandidate_iff_lowerCandidate <;> assumption

#print axioms recovered_23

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
  | exact _root_.helperForLemma_8_9_negLowerCandidate_iff_upperCandidate
  | solve | apply _root_.helperForLemma_8_9_negLowerCandidate_iff_upperCandidate <;> assumption

#print axioms recovered_24

lemma recovered_25
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) :
    (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 =
        -(upperLowerLebesgueIntegralsOn Ω hΩ f).2 ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 =
        -(upperLowerLebesgueIntegralsOn Ω hΩ f).1 := by
  first
  | exact _root_.helperForLemma_8_9_upperLower_neg_components
  | solve | apply _root_.helperForLemma_8_9_upperLower_neg_components <;> assumption

#print axioms recovered_25

lemma recovered_26
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) (A : ℝ)
    (hUpper : (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal))
    (hLower : (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal)) :
    (upperLowerLebesgueIntegralsOn Ω hΩ f).1 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ f).2 = (A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).1 = (-A : EReal) ∧
      (upperLowerLebesgueIntegralsOn Ω hΩ (fun x => -f x)).2 = (-A : EReal) := by
  first
  | exact _root_.helperForLemma_8_9_finalize_from_component_equalities
  | solve | apply _root_.helperForLemma_8_9_finalize_from_component_equalities <;> assumption

#print axioms recovered_26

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
  | solve | apply _root_.lemma_8_9 <;> assumption

#print axioms recovered_27

theorem recovered_28
    (f g : ℝ → ℝ) (hf_measurable : Measurable f) (hg_measurable : Measurable g)
    (hf_integrable : MeasureTheory.Integrable f) (hg_integrable : MeasureTheory.Integrable g)
    (hfg_le : ∀ x : ℝ, f x ≤ g x)
    (h_integral_eq : (∫ x, f x) = ∫ x, g x) :
    f =ᵐ[MeasureTheory.volume] g := by
  first
  | exact _root_.ae_eq_of_integrable_le_and_integral_eq_on_real
  | solve | apply _root_.ae_eq_of_integrable_le_and_integral_eq_on_real <;> assumption

#print axioms recovered_28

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
  | exact _root_.proposition_8_12
  | solve | apply _root_.proposition_8_12 <;> assumption

#print axioms recovered_29
end Section03
end Chap08



end Recovery_F_dcaefcb80f3a6d8cf170f8b7
