import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section02_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_29f4e14c30d0a9002bb95492



section Chap08
section Section02

/-  Definition 8.5 (Majorization): for functions `f, g : Ω → ℝ`, `f` majorizes `g`
(equivalently, `g` minorizes `f`) iff `∀ x : Ω, f x ≥ g x`. -/

def recovered_0 {Ω : Type*} (f g : Ω → ℝ) : Prop :=
  ∀ x : Ω, f x ≥ g x

/-  Integral of a nonnegative function over a set,
encoded via an indicator on the ambient space. -/

example : @recovered_0 = @_root_.Majorizes := rfl
#print axioms recovered_0

noncomputable def recovered_1 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  ∫⁻ x, Set.indicator Ω f x ∂μ

/-  Rewrite the indicator-based set integral as a restricted lintegral. -/

example : @recovered_1 = @_root_.integralOver := rfl
#print axioms recovered_1

lemma recovered_2 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal) :
    integralOver μ Ω f = ∫⁻ x in Ω, f x ∂μ := by
  first
  | exact _root_.helperForProposition_8_3_1_integralOver_eq_setLIntegral
  | solve | apply _root_.helperForProposition_8_3_1_integralOver_eq_setLIntegral <;> assumption

#print axioms recovered_2

lemma recovered_3 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal}
    (hf : Measurable f) :
    (∫⁻ x in Ω, f x ∂μ = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 := by
  first
  | exact _root_.MeasureTheory.setLIntegral_eq_zero_iff
  | solve | apply _root_.MeasureTheory.setLIntegral_eq_zero_iff <;> assumption

#print axioms recovered_3

lemma recovered_4 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) (f : X → ENNReal) :
    0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤ := by
  first
  | exact _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top
  | solve | apply _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top <;> assumption

#print axioms recovered_4

lemma recovered_5 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal) :
    (∀ᵐ x ∂μ.restrict Ω, f x = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 := by
  first
  | exact _root_.helperForProposition_8_3_1_aeOn_restrict_bridge
  | solve | apply _root_.helperForProposition_8_3_1_aeOn_restrict_bridge <;> assumption

#print axioms recovered_5

theorem recovered_6 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f) :
    (0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤) ∧
      (integralOver μ Ω f = 0 ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0) := by
  first
  | exact _root_.proposition_8_3_1
  | solve | apply _root_.proposition_8_3_1 <;> assumption

#print axioms recovered_6

theorem recovered_7 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f)
    (c : ENNReal) (hc : 0 < c) :
    integralOver μ Ω (fun x => c * f x) = c * integralOver μ Ω f := by
  first
  | exact _root_.proposition_8_3_2
  | solve | apply _root_.proposition_8_3_2 <;> assumption

#print axioms recovered_7

noncomputable def recovered_8 {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : X → ENNReal :=
  letI : DecidablePred (fun x => x ∈ Ω) := Classical.decPred (fun x => x ∈ Ω)
  fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

/-  Proposition 8.3.3: if `f, g : Ω → [0, ∞]` are measurable and `f x ≤ g x` for all
`x ∈ Ω`, then the indicator-defined integral over `Ω` is monotone after extending by zero:
`∫_Ω f dμ ≤ ∫_Ω g dμ`. -/

example : @recovered_8 = @_root_.extendByZero := rfl
#print axioms recovered_8

theorem recovered_9 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ x : Ω, f x ≤ g x) :
    integralOver μ Ω (extendByZero Ω f) ≤ integralOver μ Ω (extendByZero Ω g) := by
  first
  | exact _root_.proposition_8_3_3
  | solve | apply _root_.proposition_8_3_3 <;> assumption

#print axioms recovered_9

lemma recovered_10 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    ∀ᵐ x ∂μ, Set.indicator Ω u x = Set.indicator Ω v x := by
  first
  | exact _root_.helperForProposition_8_3_4_ae_indicator_congr
  | solve | apply _root_.helperForProposition_8_3_4_ae_indicator_congr <;> assumption

#print axioms recovered_10

lemma recovered_11 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    integralOver μ Ω u = integralOver μ Ω v := by
  first
  | exact _root_.helperForProposition_8_3_4_integralOver_congr_aeOn
  | solve | apply _root_.helperForProposition_8_3_4_integralOver_congr_aeOn <;> assumption

#print axioms recovered_11

theorem recovered_12 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g)
    (hfg : ∀ᵐ x ∂μ, x ∈ Ω → extendByZero Ω f x = extendByZero Ω g x) :
    integralOver μ Ω (extendByZero Ω f) = integralOver μ Ω (extendByZero Ω g) := by
  first
  | exact _root_.proposition_8_3_4
  | solve | apply _root_.proposition_8_3_4 <;> assumption

#print axioms recovered_12

lemma recovered_13 {X : Type*}
    {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    Set.indicator Ω (Set.indicator Ω' u) = Set.indicator Ω' u := by
  first
  | exact _root_.helperForProposition_8_3_5_indicator_collapse_under_subset
  | solve | apply _root_.helperForProposition_8_3_5_indicator_collapse_under_subset <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    integralOver μ Ω' u = integralOver μ Ω (Set.indicator Ω' u) := by
  first
  | exact _root_.helperForProposition_8_3_5_integralOver_indicator_eq
  | solve | apply _root_.helperForProposition_8_3_5_integralOver_indicator_eq <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    integralOver μ Ω' u ≤ integralOver μ Ω u := by
  first
  | exact _root_.helperForProposition_8_3_5_integralOver_mono_subset
  | solve | apply _root_.helperForProposition_8_3_5_integralOver_mono_subset <;> assumption

#print axioms recovered_15

theorem recovered_16 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω Ω' : Set X} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω') (hΩ'sub : Ω' ⊆ Ω)
    {f : Ω → ENNReal} (hf : Measurable f) :
    integralOver μ Ω' (extendByZero Ω f) =
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ∧
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ≤
        integralOver μ Ω (extendByZero Ω f) := by
  first
  | exact _root_.proposition_8_3_5
  | solve | apply _root_.proposition_8_3_5 <;> assumption

#print axioms recovered_16

def recovered_17 {n : ℕ} (Ω : Set (Fin n → ℝ))
    (s : (Fin n → ℝ) → ENNReal) : Prop :=
  ∃ (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)),
    (∀ k : Fin m, MeasurableSet (E k)) ∧
      (∀ k : Fin m, E k ⊆ Ω) ∧
      s = fun x =>
        ∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x

/-  Integral formula for a represented non-negative simple function. -/

example : @recovered_17 = @_root_.IsNonnegativeSimpleFunctionOn := rfl
#print axioms recovered_17

noncomputable def recovered_18 {n : ℕ}
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)) : ENNReal :=
  ∑ k : Fin m, (a k : ENNReal) * MeasureTheory.volume (E k)

/-  For a represented simple function, integration over `Ω` matches the coefficient-measure sum. -/

example : @recovered_18 = @_root_.nonnegativeSimpleFunctionIntegral := rfl
#print axioms recovered_18

theorem recovered_19 {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ))
    (hE_meas : ∀ k : Fin m, MeasurableSet (E k))
    (hE_sub : ∀ k : Fin m, E k ⊆ Ω) :
    (∫⁻ x in Ω,
        (∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x)
          ∂MeasureTheory.volume)
      = nonnegativeSimpleFunctionIntegral (n := n) m a E := by
  first
  | exact _root_.lintegral_eq_nonnegativeSimpleFunctionIntegral
  | solve | apply _root_.lintegral_eq_nonnegativeSimpleFunctionIntegral <;> assumption

#print axioms recovered_19

noncomputable def recovered_20 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ⨆ (s : (Fin n → ℝ) → ENNReal) (_hs : IsNonnegativeSimpleFunctionOn Ω s)
      (_hdom : ∀ x ∈ Ω, s x ≤ f x), ∫⁻ x in Ω, s x ∂MeasureTheory.volume

/-  Definition 8.6 (Lebesgue integral for non-negative functions): define `∫_Ω f dx` by the
restricted Lebesgue integral. -/

example : @recovered_20 = @_root_.lebesgueIntegralNonnegSup := rfl
#print axioms recovered_20

noncomputable def recovered_21 {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ∫⁻ x in Ω, f x ∂MeasureTheory.volume

/-  Lemma 8.5 (Interchange of addition and integration): if `Ω ⊆ ℝ^n` is measurable and
`f, g : Ω → [0, ∞]` are measurable, then integrating `f + g` over `Ω` equals the sum of
the integrals of `f` and `g` over `Ω`. -/

example : @recovered_21 = @_root_.lebesgueIntegralNonneg := rfl
#print axioms recovered_21

theorem recovered_22
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  first
  | exact _root_.lintegral_add_on_measurableSet_subtype
  | solve | apply _root_.lintegral_add_on_measurableSet_subtype <;> assumption

#print axioms recovered_22

theorem recovered_23
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    (f : ℕ → Ω → ENNReal) (hf : ∀ k : ℕ, Measurable (f k)) :
    ∫⁻ x : Ω, Filter.liminf (fun k => f k x) Filter.atTop
      ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) ≤
      Filter.liminf
        (fun k : ℕ =>
          ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))))
        Filter.atTop := by
  first
  | exact _root_.lintegral_liminf_le_liminf_lintegral_subtype
  | solve | apply _root_.lintegral_liminf_le_liminf_lintegral_subtype <;> assumption

#print axioms recovered_23

lemma recovered_24 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ENNReal}
    (hs : IsNonnegativeSimpleFunctionOn Ω s) :
    ∀ x ∉ Ω, s x = 0 := by
  first
  | exact _root_.isNonnegativeSimpleFunctionOn_eq_zero_outside
  | solve | apply _root_.isNonnegativeSimpleFunctionOn_eq_zero_outside <;> assumption

#print axioms recovered_24

lemma recovered_25 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {f s : (Fin n → ℝ) → ENNReal}
    (hs : IsNonnegativeSimpleFunctionOn Ω s)
    (hdom : ∀ x ∈ Ω, s x ≤ f x) :
    (∫⁻ x in Ω, s x ∂MeasureTheory.volume) ≤
      (∫⁻ x in Ω, f x ∂MeasureTheory.volume) := by
  first
  | exact _root_.lintegral_le_of_isNonnegativeSimpleFunctionOn_minorized
  | solve | apply _root_.lintegral_le_of_isNonnegativeSimpleFunctionOn_minorized <;> assumption

#print axioms recovered_25

lemma recovered_26 {n : ℕ}
    {Ω t : Set (Fin n → ℝ)} (ht : MeasurableSet t) (htΩ : t ⊆ Ω)
    (φ : MeasureTheory.SimpleFunc (Fin n → ℝ) NNReal) :
    IsNonnegativeSimpleFunctionOn Ω
      (fun x => ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x) := by
  first
  | exact _root_.isNonnegativeSimpleFunctionOn_of_restricted_nnreal_simpleFunc
  | solve | apply _root_.isNonnegativeSimpleFunctionOn_of_restricted_nnreal_simpleFunc <;> assumption

#print axioms recovered_26

theorem recovered_27 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal)
    (hΩ : MeasureTheory.NullMeasurableSet Ω MeasureTheory.volume)
    (hf : AEMeasurable f (MeasureTheory.volume.restrict Ω)) :
    lebesgueIntegralNonneg Ω f = lebesgueIntegralNonnegSup Ω f := by
  first
  | exact _root_.lebesgueIntegralNonneg_eq_iSup_simple
  | solve | apply _root_.lebesgueIntegralNonneg_eq_iSup_simple <;> assumption

#print axioms recovered_27

lemma recovered_28 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) (g : (Fin n → ℝ) → ENNReal) :
    lebesgueIntegralNonneg Ω g
      = ∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_8_1_subtypeIntegral_repr
  | solve | apply _root_.helperForTheorem_8_1_subtypeIntegral_repr <;> assumption

#print axioms recovered_28

lemma recovered_29 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone (fun k => fun x : Ω => f k x) := by
  first
  | exact _root_.helperForTheorem_8_1_subtypePointwiseMonotone
  | solve | apply _root_.helperForTheorem_8_1_subtypePointwiseMonotone <;> assumption

#print axioms recovered_29

lemma recovered_30 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone
      (fun k =>
        ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  first
  | exact _root_.helperForTheorem_8_1_subtypeIntegral_monotone
  | solve | apply _root_.helperForTheorem_8_1_subtypeIntegral_monotone <;> assumption

#print axioms recovered_30

lemma recovered_31 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    ∫⁻ x : Ω, (⨆ k, f k x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      ⨆ k, ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_8_1_subtype_mct_identity
  | solve | apply _root_.helperForTheorem_8_1_subtype_mct_identity <;> assumption

#print axioms recovered_31

theorem recovered_32 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun n => f n x)) :
    (0 ≤ lebesgueIntegralNonneg Ω (f 0) ∧
      Monotone (fun n => lebesgueIntegralNonneg Ω (f n))) ∧
      lebesgueIntegralNonneg Ω (fun x => ⨆ n, f n x) =
        ⨆ n, lebesgueIntegralNonneg Ω (f n) := by
  first
  | exact _root_.lebesgue_monotone_convergence
  | solve | apply _root_.lebesgue_monotone_convergence <;> assumption

#print axioms recovered_32

lemma recovered_33
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    ∀ k : ℕ, Measurable (fun x : Ω => g (k + 1) x) := by
  first
  | exact _root_.helperForTheorem_8_2_shiftedFamily_measurable
  | solve | apply _root_.helperForTheorem_8_2_shiftedFamily_measurable <;> assumption

#print axioms recovered_33

lemma recovered_34
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    Measurable (fun x : Ω => ∑' k : ℕ, g (k + 1) x) := by
  first
  | exact _root_.helperForTheorem_8_2_tsum_measurable
  | solve | apply _root_.helperForTheorem_8_2_tsum_measurable <;> assumption

#print axioms recovered_34

lemma recovered_35
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    ∀ k : ℕ,
      AEMeasurable (fun x : Ω => g (k + 1) x)
        (MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_8_2_shiftedFamily_aemeasurable
  | solve | apply _root_.helperForTheorem_8_2_shiftedFamily_aemeasurable <;> assumption

#print axioms recovered_35

lemma recovered_36
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    (∫⁻ x : Ω, (∑' k : ℕ, g (k + 1) x)
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) =
      ∑' k : ℕ, ∫⁻ x : Ω, g (k + 1) x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_8_2_lintegral_tsum
  | solve | apply _root_.helperForTheorem_8_2_lintegral_tsum <;> assumption

#print axioms recovered_36

theorem recovered_37
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    (g : ℕ → Ω → ENNReal) (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    Measurable (fun x : Ω => ∑' k : ℕ, g (k + 1) x) ∧
      (∫⁻ x : Ω, (∑' k : ℕ, g (k + 1) x)
          ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) =
        ∑' k : ℕ, ∫⁻ x : Ω, g (k + 1) x
          ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.lintegral_tsum_subtype_eq_tsum_lintegral_subtype
  | solve | apply _root_.lintegral_tsum_subtype_eq_tsum_lintegral_subtype <;> assumption

#print axioms recovered_37

theorem recovered_38
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {f : Ω → ENNReal}
    (hf : Measurable f) (hfin : (∫⁻ ω, f ω ∂μ) < ⊤) :
    ∀ᵐ ω ∂μ, f ω < ⊤ := by
  first
  | exact _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top
  | solve | apply _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top <;> assumption

#print axioms recovered_38

theorem recovered_39
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω) {f : Ω → ENNReal}
    (hf : Measurable f)
    (hfin :
      (∫⁻ x : Ω, f x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) < ⊤) :
    ∀ᵐ x : Ω ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))), f x < ⊤ := by
  first
  | exact _root_.lemma_8_7_ae_lt_top_on_measurable_set
  | solve | apply _root_.lemma_8_7_ae_lt_top_on_measurable_set <;> assumption

#print axioms recovered_39

theorem recovered_40
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) ≥
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  first
  | exact _root_.proposition_8_5_lintegral_add_ge
  | solve | apply _root_.proposition_8_5_lintegral_add_ge <;> assumption

#print axioms recovered_40

theorem recovered_41
    {n : ℕ} (Ω : ℕ → Set (Fin n → ℝ))
    (hmeas : ∀ k : ℕ, MeasurableSet (Ω k))
    (hsum : (∑' k : ℕ, MeasureTheory.volume (Ω k)) < ⊤) :
    MeasureTheory.volume (⋂ N : ℕ, ⋃ k ≥ N, Ω k) = 0 := by
  first
  | exact _root_.lemma_8_8_borel_cantelli
  | solve | apply _root_.lemma_8_8_borel_cantelli <;> assumption

#print axioms recovered_41

lemma recovered_42
    {x : ℝ}
    (h : ∃ aq : ℕ × ℕ, 0 < aq.2 ∧ x = (aq.1 : ℝ) / (aq.2 : ℝ)) :
    x ∈ Set.range ((↑) : ℚ → ℝ) := by
  first
  | exact _root_.helperForProposition_8_6_rational_of_exists_exact_ratio
  | solve | apply _root_.helperForProposition_8_6_rational_of_exists_exact_ratio <;> assumption

#print axioms recovered_42

lemma recovered_43
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} :
    ({aq : ℕ × ℕ |
      0 < aq.1 ∧ 0 < aq.2 ∧ aq.2 ≤ N ∧
      |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}).Finite := by
  first
  | exact _root_.helperForProposition_8_6_finite_pairs_if_denominator_bounded
  | solve | apply _root_.helperForProposition_8_6_finite_pairs_if_denominator_bounded <;> assumption

#print axioms recovered_43

lemma recovered_44
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (hInf : Set.Infinite
      {aq : ℕ × ℕ |
        0 < aq.1 ∧ 0 < aq.2 ∧ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}) :
    LiouvilleWith p x := by
  first
  | exact _root_.helperForProposition_8_6_liouvilleWith_of_infinite_pairs_nonrational
  | solve | apply _root_.helperForProposition_8_6_liouvilleWith_of_infinite_pairs_nonrational <;> assumption

#print axioms recovered_44

lemma recovered_45
    {p : ℝ} (hp : 2 < p) :
    MeasureTheory.volume {x : ℝ | LiouvilleWith p x} = 0 := by
  first
  | exact _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero
  | solve | apply _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero <;> assumption

#print axioms recovered_45

theorem recovered_46
    {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    MeasureTheory.volume
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          Set.Infinite
            {aq : ℕ × ℕ |
              0 < aq.1 ∧ 0 < aq.2 ∧
                |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}} = 0 := by
  first
  | exact _root_.proposition_8_6_measure_zero_of_infinitely_many_rational_approximations
  | solve | apply _root_.proposition_8_6_measure_zero_of_infinitely_many_rational_approximations <;> assumption

#print axioms recovered_46

def recovered_47 (τ : ℝ) (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ

/-  Helper for Theorem 8.3: increasing the exponent preserves the Diophantine lower-bound
property. -/

example : @recovered_47 = @_root_.helperForTheorem_8_3_diophantineExponent := rfl
#print axioms recovered_47

lemma recovered_48
    {τ τ' x : ℝ} (hτ : τ ≤ τ') :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent τ' x := by
  first
  | exact _root_.helperForTheorem_8_3_monotone_in_exponent
  | solve | apply _root_.helperForTheorem_8_3_monotone_in_exponent <;> assumption

#print axioms recovered_48

lemma recovered_49
    {τ δ x : ℝ} (hδ : 0 ≤ δ) :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent (τ + δ) x := by
  first
  | exact _root_.helperForTheorem_8_3_monotone_in_exponent_add_nonneg
  | solve | apply _root_.helperForTheorem_8_3_monotone_in_exponent_add_nonneg <;> assumption

#print axioms recovered_49

lemma recovered_50
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent (τ + 1) x := by
  first
  | exact _root_.helperForTheorem_8_3_diophantineExponent_succ
  | solve | apply _root_.helperForTheorem_8_3_diophantineExponent_succ <;> assumption

#print axioms recovered_50

lemma recovered_51
    {τ τ' x : ℝ} (hτ : τ < τ') :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent τ' x := by
  first
  | exact _root_.helperForTheorem_8_3_monotone_in_exponent_strict
  | solve | apply _root_.helperForTheorem_8_3_monotone_in_exponent_strict <;> assumption

#print axioms recovered_51

lemma recovered_52
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.helperForTheorem_8_3_diophantineExponent_iff_denominator_ne_zero
  | solve | apply _root_.helperForTheorem_8_3_diophantineExponent_iff_denominator_ne_zero <;> assumption

#print axioms recovered_52

lemma recovered_53
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| > c / (q : ℝ) ^ τ := by
  first
  | exact _root_.helperForTheorem_8_3_diophantineExponent_strict_of_non_strict
  | solve | apply _root_.helperForTheorem_8_3_diophantineExponent_strict_of_non_strict <;> assumption

#print axioms recovered_53

def recovered_54 (x : ℝ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
      |x - (a : ℝ) / (q : ℝ)| > C / (Int.natAbs q : ℝ) ^ p

/-  Helper for Theorem 8.3: strict integer-denominator Diophantine bounds imply the
corresponding non-strict bounds. -/

example : @recovered_54 = @_root_.IsDiophantineReal := rfl
#print axioms recovered_54

lemma recovered_55
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
        |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p := by
  first
  | exact _root_.helperForTheorem_8_3_exists_non_strict_parameters_of_IsDiophantineReal
  | solve | apply _root_.helperForTheorem_8_3_exists_non_strict_parameters_of_IsDiophantineReal <;> assumption

#print axioms recovered_55

lemma recovered_56
    {x : ℝ}
    (hx : ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
        |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p) :
    IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_exists_non_strict_parameters
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_of_exists_non_strict_parameters <;> assumption

#print axioms recovered_56

lemma recovered_57
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
        ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
          |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_non_strict_parameters
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_non_strict_parameters <;> assumption

#print axioms recovered_57

lemma recovered_58
    (a q : ℤ) (hq : q ≠ 0) :
    ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ) = (a : ℝ) / (q : ℝ) := by
  first
  | exact _root_.helperForTheorem_8_3_signed_numerator_div_natAbs_eq_div_int
  | solve | apply _root_.helperForTheorem_8_3_signed_numerator_div_natAbs_eq_div_int <;> assumption

#print axioms recovered_58

lemma recovered_59
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ τ : ℝ, 0 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.exists_exponent_of_isDiophantineReal
  | solve | apply _root_.exists_exponent_of_isDiophantineReal <;> assumption

#print axioms recovered_59

lemma recovered_60
    {x τ : ℝ} (hτ : 0 < τ)
    (hx : helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent <;> assumption

#print axioms recovered_60

lemma recovered_61
    {x τ : ℝ} (hτ : 1 < τ)
    (hx : helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one <;> assumption

#print axioms recovered_61

lemma recovered_62
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 0 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_positive_exponent
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_positive_exponent <;> assumption

#print axioms recovered_62

lemma recovered_63
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_exists_exponent_gt_one_of_IsDiophantineReal
  | solve | apply _root_.helperForTheorem_8_3_exists_exponent_gt_one_of_IsDiophantineReal <;> assumption

#print axioms recovered_63

lemma recovered_64
    {x : ℝ}
    (hx : ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_exists_exponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_of_exists_exponent_gt_one <;> assumption

#print axioms recovered_64

lemma recovered_65
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one <;> assumption

#print axioms recovered_65

lemma recovered_66
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_exists_exponent_gt_one_of_ae_isDiophantineReal
  | solve | apply _root_.helperForTheorem_8_3_ae_exists_exponent_gt_one_of_ae_isDiophantineReal <;> assumption

#print axioms recovered_66

lemma recovered_67
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_ae_exists_exponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_ae_exists_exponent_gt_one <;> assumption

#print axioms recovered_67

lemma recovered_68
    : (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ↔
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) := by
  first
  | exact _root_.helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one <;> assumption

#print axioms recovered_68

lemma recovered_69
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant
  | solve | apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant <;> assumption

#print axioms recovered_69

lemma recovered_70
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero
  | solve | apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero <;> assumption

#print axioms recovered_70

lemma recovered_71
    {τ : ℝ} :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_ae_iff_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_ae_iff_volume_complement_zero <;> assumption

#print axioms recovered_71

lemma recovered_72
    {τ : ℝ}
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_of_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_ae_of_volume_complement_zero <;> assumption

#print axioms recovered_72

lemma recovered_73
    {τ : ℝ}
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_volume_complement_zero_of_ae
  | solve | apply _root_.helperForTheorem_8_3_volume_complement_zero_of_ae <;> assumption

#print axioms recovered_73

lemma recovered_74
    {τ : ℝ}
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) := by
  first
  | exact _root_.helperForTheorem_8_3_full_measure_pair_of_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_full_measure_pair_of_volume_complement_zero <;> assumption

#print axioms recovered_74

lemma recovered_75
    {τ : ℝ} :
    (MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_full_measure_pair_iff_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_full_measure_pair_iff_volume_complement_zero <;> assumption

#print axioms recovered_75
end Section02
end Chap08



end Recovery_F_29f4e14c30d0a9002bb95492
