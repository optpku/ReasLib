import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section02_part1
import ReasLib.MeasureTheory.Integral.Indicator
import ReasLib.MeasureTheory.Integral.SimpleMinorant
import ReasLib.NumberTheory.DiophantineApproximation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_29f4e14c30d0a9002bb95492

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap08
section Section02

                                                                                  
                                                              

def recovered_0 {Ω : Type*} (f g : Ω → ℝ) : Prop :=
  ∀ x : Ω, f x ≥ g x

                                                  
                                                 

example : @recovered_0 = (by first | exact @_root_.Majorizes | (apply _root_.Majorizes <;> assumption) | (intros; apply _root_.Majorizes <;> assumption)) := rfl
#print axioms recovered_0
abbrev Majorizes {Ω : Type*} (f g : Ω → ℝ) : Prop :=
  ∀ x : Ω, f x ≥ g x

                                                  
                                                 

noncomputable def recovered_1 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  ∫⁻ x, Set.indicator Ω f x ∂μ

                                                                          

example : @recovered_1 = (by first | exact @_root_.integralOver | (apply _root_.integralOver <;> assumption) | (intros; apply _root_.integralOver <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev integralOver {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  ∫⁻ x, Set.indicator Ω f x ∂μ

                                                                          

lemma recovered_2 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal) :
    integralOver μ Ω f = ∫⁻ x in Ω, f x ∂μ := by
  first
  | exact _root_.MeasureTheory.indicatorLIntegral_eq_setLIntegral
  | exact _root_.MeasureTheory.indicatorLIntegral_eq_setLIntegral (X := X) (μ := μ) (Ω := Ω) (hΩ := hΩ) (f := f)
  | solve | apply _root_.MeasureTheory.indicatorLIntegral_eq_setLIntegral <;> assumption
  | solve | symm; apply _root_.MeasureTheory.indicatorLIntegral_eq_setLIntegral <;> assumption

#print axioms recovered_2
alias «helperForProposition_8_3_1_integralOver_eq_setLIntegral» := recovered_2

lemma recovered_3 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal}
    (hf : Measurable f) :
    (∫⁻ x in Ω, f x ∂μ = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 := by
  first
  | exact _root_.MeasureTheory.setLIntegral_eq_zero_iff
  | exact _root_.MeasureTheory.setLIntegral_eq_zero_iff (X := X) (μ := μ) (Ω := Ω) (hΩ := hΩ) (f := f) (hf := hf)
  | solve | apply _root_.MeasureTheory.setLIntegral_eq_zero_iff <;> assumption
  | solve | symm; apply _root_.MeasureTheory.setLIntegral_eq_zero_iff <;> assumption

#print axioms recovered_3
alias «helperForProposition_8_3_1_setLIntegral_eq_zero_iff_aeOn» := recovered_3

lemma recovered_4 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) (f : X → ENNReal) :
    0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤ := by
  first
  | exact _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top
  | exact _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top (X := X) (μ := μ) (Ω := Ω) (f := f)
  | solve | apply _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_3_1_integralOver_nonneg_le_top <;> assumption

#print axioms recovered_4
alias «helperForProposition_8_3_1_integralOver_nonneg_le_top» := recovered_4

lemma recovered_5 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω) (f : X → ENNReal) :
    (∀ᵐ x ∂μ.restrict Ω, f x = 0) ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 := by
  first
  | exact _root_.MeasureTheory.ae_restrict_iff'
  | exact _root_.MeasureTheory.ae_restrict_iff' (X := X) (μ := μ) (Ω := Ω) (hΩ := hΩ) (f := f)
  | solve | apply _root_.MeasureTheory.ae_restrict_iff' <;> assumption
  | solve | symm; apply _root_.MeasureTheory.ae_restrict_iff' <;> assumption

#print axioms recovered_5
alias «helperForProposition_8_3_1_aeOn_restrict_bridge» := recovered_5

theorem recovered_6 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f) :
    (0 ≤ integralOver μ Ω f ∧ integralOver μ Ω f ≤ ⊤) ∧
      (integralOver μ Ω f = 0 ↔ ∀ᵐ x ∂μ, x ∈ Ω → f x = 0) := by
  first
  | exact _root_.proposition_8_3_1
  | exact _root_.proposition_8_3_1 (X := X) (μ := μ) (Ω := Ω) (hΩ := hΩ) (f := f) (hf := hf)
  | solve | apply _root_.proposition_8_3_1 <;> assumption
  | solve | symm; apply _root_.proposition_8_3_1 <;> assumption

#print axioms recovered_6
alias «proposition_8_3_1» := recovered_6

theorem recovered_7 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f : X → ENNReal} (hf : Measurable f)
    (c : ENNReal) (hc : 0 < c) :
    integralOver μ Ω (fun x => c * f x) = c * integralOver μ Ω f := by
  unfold integralOver
  calc
    ∫⁻ x, Set.indicator Ω (fun x => c * f x) x ∂μ
        = ∫⁻ x, c * Set.indicator Ω f x ∂μ := by
            congr with x
            by_cases hx : x ∈ Ω <;> simp [hx]
    _ = c * ∫⁻ x, Set.indicator Ω f x ∂μ := by
          simpa using MeasureTheory.lintegral_const_mul c (hf.indicator hΩ)
#print axioms recovered_7
alias «proposition_8_3_2» := recovered_7

noncomputable def recovered_8 {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : X → ENNReal :=
  letI : DecidablePred (fun x => x ∈ Ω) := Classical.decPred (fun x => x ∈ Ω)
  fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

                                                                                    
                                                                                          
                         

theorem recovered_owner_equation_8 {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : recovered_8 (X := X) (Ω := Ω) (f := f) = (_root_.extendByZero Ω f) := by
  classical
  funext x
  rw [_root_.extendByZero_apply]
  rfl
#print axioms recovered_owner_equation_8
#print axioms recovered_8
noncomputable abbrev extendByZero {X : Type*} (Ω : Set X) (f : Ω → ENNReal) : X → ENNReal :=
  letI : DecidablePred (fun x => x ∈ Ω) := Classical.decPred (fun x => x ∈ Ω)
  fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

                                                                                    
                                                                                          
                         

theorem recovered_9 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ x : Ω, f x ≤ g x) :
    integralOver μ Ω (extendByZero Ω f) ≤ integralOver μ Ω (extendByZero Ω g) := by
  unfold integralOver
  refine MeasureTheory.lintegral_mono ?_
  intro x
  by_cases hx : x ∈ Ω
  · simp [hx, extendByZero, hfg ⟨x, hx⟩]
  · simp [hx]
#print axioms recovered_9
alias «proposition_8_3_3» := recovered_9

lemma recovered_10 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω : Set X} {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    ∀ᵐ x ∂μ, Set.indicator Ω u x = Set.indicator Ω v x := by
  filter_upwards [huv] with x hx
  by_cases hmem : x ∈ Ω
  · simp [hmem, hx hmem]
  · simp [hmem]

/-  Helper for Proposition 8.3.4: a.e.-on-`Ω` equality implies equality of
indicator-defined integrals over `Ω`. -/

#print axioms recovered_10
alias «helperForProposition_8_3_4_ae_indicator_congr» := recovered_10

lemma recovered_11 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Ω : Set X) {u v : X → ENNReal}
    (huv : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    integralOver μ Ω u = integralOver μ Ω v := by
  first
  | exact _root_.MeasureTheory.indicatorLIntegral_congr_aeOn
  | exact _root_.MeasureTheory.indicatorLIntegral_congr_aeOn (X := X) (μ := μ) (Ω := Ω) (u := u) (v := v) (huv := huv)
  | solve | apply _root_.MeasureTheory.indicatorLIntegral_congr_aeOn <;> assumption
  | solve | symm; apply _root_.MeasureTheory.indicatorLIntegral_congr_aeOn <;> assumption

#print axioms recovered_11
alias «helperForProposition_8_3_4_integralOver_congr_aeOn» := recovered_11

theorem recovered_12 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {f g : Ω → ENNReal} (hf : Measurable f)
    (hg : Measurable g)
    (hfg : ∀ᵐ x ∂μ, x ∈ Ω → extendByZero Ω f x = extendByZero Ω g x) :
    integralOver μ Ω (extendByZero Ω f) = integralOver μ Ω (extendByZero Ω g) := by
  exact helperForProposition_8_3_4_integralOver_congr_aeOn μ Ω hfg
#print axioms recovered_12
alias «proposition_8_3_4» := recovered_12

lemma recovered_13 {X : Type*}
    {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    Set.indicator Ω (Set.indicator Ω' u) = Set.indicator Ω' u := by
  first
  | exact _root_.helperForProposition_8_3_5_indicator_collapse_under_subset
  | exact _root_.helperForProposition_8_3_5_indicator_collapse_under_subset (X := X) (Ω := Ω) (Ω' := Ω') (hΩ'sub := hΩ'sub) (u := u)
  | solve | apply _root_.helperForProposition_8_3_5_indicator_collapse_under_subset <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_3_5_indicator_collapse_under_subset <;> assumption

#print axioms recovered_13
alias «helperForProposition_8_3_5_indicator_collapse_under_subset» := recovered_13

lemma recovered_14 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    integralOver μ Ω' u = integralOver μ Ω (Set.indicator Ω' u) := by
  first
  | exact _root_.MeasureTheory.indicatorLIntegral_indicator_of_subset
  | exact _root_.MeasureTheory.indicatorLIntegral_indicator_of_subset (X := X) (μ := μ) (Ω := Ω) (Ω' := Ω') (hΩ'sub := hΩ'sub) (u := u)
  | solve | apply _root_.MeasureTheory.indicatorLIntegral_indicator_of_subset <;> assumption
  | solve | symm; apply _root_.MeasureTheory.indicatorLIntegral_indicator_of_subset <;> assumption

#print axioms recovered_14
alias «helperForProposition_8_3_5_integralOver_indicator_eq» := recovered_14

lemma recovered_15 {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} (hΩ'sub : Ω' ⊆ Ω) (u : X → ENNReal) :
    integralOver μ Ω' u ≤ integralOver μ Ω u := by
  first
  | exact _root_.MeasureTheory.indicatorLIntegral_mono_set
  | exact _root_.MeasureTheory.indicatorLIntegral_mono_set (X := X) (μ := μ) (Ω := Ω) (Ω' := Ω') (hΩ'sub := hΩ'sub) (u := u)
  | solve | apply _root_.MeasureTheory.indicatorLIntegral_mono_set <;> assumption
  | solve | symm; apply _root_.MeasureTheory.indicatorLIntegral_mono_set <;> assumption

#print axioms recovered_15
alias «helperForProposition_8_3_5_integralOver_mono_subset» := recovered_15

theorem recovered_16 {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {Ω Ω' : Set X} (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω') (hΩ'sub : Ω' ⊆ Ω)
    {f : Ω → ENNReal} (hf : Measurable f) :
    integralOver μ Ω' (extendByZero Ω f) =
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ∧
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f)) ≤
        integralOver μ Ω (extendByZero Ω f) := by
  constructor
  · exact helperForProposition_8_3_5_integralOver_indicator_eq μ hΩ'sub (extendByZero Ω f)
  · calc
      integralOver μ Ω (Set.indicator Ω' (extendByZero Ω f))
          = integralOver μ Ω' (extendByZero Ω f) := by
              symm
              exact
                helperForProposition_8_3_5_integralOver_indicator_eq μ hΩ'sub
                  (extendByZero Ω f)
      _ ≤ integralOver μ Ω (extendByZero Ω f) :=
        helperForProposition_8_3_5_integralOver_mono_subset μ hΩ'sub (extendByZero Ω f)
#print axioms recovered_16
alias «proposition_8_3_5» := recovered_16

def recovered_17 {n : ℕ} (Ω : Set (Fin n → ℝ))
    (s : (Fin n → ℝ) → ENNReal) : Prop :=
  ∃ (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)),
    (∀ k : Fin m, MeasurableSet (E k)) ∧
      (∀ k : Fin m, E k ⊆ Ω) ∧
      s = fun x =>
        ∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x

                                                                       

example : @recovered_17 = (by first | exact @_root_.IsNonnegativeSimpleFunctionOn | (apply _root_.IsNonnegativeSimpleFunctionOn <;> assumption) | (intros; apply _root_.IsNonnegativeSimpleFunctionOn <;> assumption)) := rfl
#print axioms recovered_17
abbrev IsNonnegativeSimpleFunctionOn {n : ℕ} (Ω : Set (Fin n → ℝ))
    (s : (Fin n → ℝ) → ENNReal) : Prop :=
  ∃ (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)),
    (∀ k : Fin m, MeasurableSet (E k)) ∧
      (∀ k : Fin m, E k ⊆ Ω) ∧
      s = fun x =>
        ∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x

                                                                       

noncomputable def recovered_18 {n : ℕ}
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)) : ENNReal :=
  ∑ k : Fin m, (a k : ENNReal) * MeasureTheory.volume (E k)

                                                                                                   

example : @recovered_18 = (by first | exact @_root_.nonnegativeSimpleFunctionIntegral | (apply _root_.nonnegativeSimpleFunctionIntegral <;> assumption) | (intros; apply _root_.nonnegativeSimpleFunctionIntegral <;> assumption)) := rfl
#print axioms recovered_18
noncomputable abbrev nonnegativeSimpleFunctionIntegral {n : ℕ}
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set (Fin n → ℝ)) : ENNReal :=
  ∑ k : Fin m, (a k : ENNReal) * MeasureTheory.volume (E k)

                                                                                                   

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
  | exact _root_.MeasureTheory.setLIntegral_sum_mul_indicator
  | exact _root_.MeasureTheory.setLIntegral_sum_mul_indicator (n := n) (Ω := Ω) (m := m) (a := a) (E := E) (hE_meas := hE_meas) (hE_sub := hE_sub)
  | solve | apply _root_.MeasureTheory.setLIntegral_sum_mul_indicator <;> assumption
  | solve | symm; apply _root_.MeasureTheory.setLIntegral_sum_mul_indicator <;> assumption

#print axioms recovered_19
alias «lintegral_eq_nonnegativeSimpleFunctionIntegral» := recovered_19

noncomputable def recovered_20 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ⨆ (s : (Fin n → ℝ) → ENNReal) (_hs : IsNonnegativeSimpleFunctionOn Ω s)
      (_hdom : ∀ x ∈ Ω, s x ≤ f x), ∫⁻ x in Ω, s x ∂MeasureTheory.volume

                                                                                           
                                

example : @recovered_20 = (by first | exact @_root_.lebesgueIntegralNonnegSup | (apply _root_.lebesgueIntegralNonnegSup <;> assumption) | (intros; apply _root_.lebesgueIntegralNonnegSup <;> assumption)) := rfl
#print axioms recovered_20
noncomputable abbrev lebesgueIntegralNonnegSup {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ⨆ (s : (Fin n → ℝ) → ENNReal) (_hs : IsNonnegativeSimpleFunctionOn Ω s)
      (_hdom : ∀ x ∈ Ω, s x ≤ f x), ∫⁻ x in Ω, s x ∂MeasureTheory.volume

                                                                                           
                                

noncomputable def recovered_21 {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ∫⁻ x in Ω, f x ∂MeasureTheory.volume

                                                                                       
                                                                                       
                                         

example : @recovered_21 = (by first | exact @_root_.lebesgueIntegralNonneg | (apply _root_.lebesgueIntegralNonneg <;> assumption) | (intros; apply _root_.lebesgueIntegralNonneg <;> assumption)) := rfl
#print axioms recovered_21
noncomputable abbrev lebesgueIntegralNonneg {n : ℕ}
    (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ENNReal) : ENNReal :=
  ∫⁻ x in Ω, f x ∂MeasureTheory.volume

                                                                                       
                                                                                       
                                         

theorem recovered_22
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  first
  | exact _root_.MeasureTheory.lintegral_add_left
  | exact _root_.MeasureTheory.lintegral_add_left (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (g := g) (hf := hf) (hg := hg)
  | solve | apply _root_.MeasureTheory.lintegral_add_left <;> assumption
  | solve | symm; apply _root_.MeasureTheory.lintegral_add_left <;> assumption

#print axioms recovered_22
alias «lintegral_add_on_measurableSet_subtype» := recovered_22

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
  | exact _root_.MeasureTheory.lintegral_liminf_le
  | exact _root_.MeasureTheory.lintegral_liminf_le (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (hf := hf)
  | solve | apply _root_.MeasureTheory.lintegral_liminf_le <;> assumption
  | solve | symm; apply _root_.MeasureTheory.lintegral_liminf_le <;> assumption

#print axioms recovered_23
alias «lintegral_liminf_le_liminf_lintegral_subtype» := recovered_23

lemma recovered_24 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ENNReal}
    (hs : IsNonnegativeSimpleFunctionOn Ω s) :
    ∀ x ∉ Ω, s x = 0 := by
  first
  | exact _root_.MeasureTheory.IsNNRealSimpleOn.eq_zero_of_notMem
  | exact _root_.MeasureTheory.IsNNRealSimpleOn.eq_zero_of_notMem (n := n) (Ω := Ω) (s := s) (hs := hs)
  | solve | apply _root_.MeasureTheory.IsNNRealSimpleOn.eq_zero_of_notMem <;> assumption
  | solve | symm; apply _root_.MeasureTheory.IsNNRealSimpleOn.eq_zero_of_notMem <;> assumption

#print axioms recovered_24
alias «isNonnegativeSimpleFunctionOn_eq_zero_outside» := recovered_24

lemma recovered_25 {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {f s : (Fin n → ℝ) → ENNReal}
    (hs : IsNonnegativeSimpleFunctionOn Ω s)
    (hdom : ∀ x ∈ Ω, s x ≤ f x) :
    (∫⁻ x in Ω, s x ∂MeasureTheory.volume) ≤
      (∫⁻ x in Ω, f x ∂MeasureTheory.volume) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.SimpleMinorant.0.MeasureTheory.lintegral_le_of_nnrealSimpleOn_minorant")
  | exact (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.SimpleMinorant.0.MeasureTheory.lintegral_le_of_nnrealSimpleOn_minorant") (n := n) (Ω := Ω) (f := f) (s := s) (hs := hs) (hdom := hdom)
  | solve | apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.SimpleMinorant.0.MeasureTheory.lintegral_le_of_nnrealSimpleOn_minorant") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.MeasureTheory.Integral.SimpleMinorant.0.MeasureTheory.lintegral_le_of_nnrealSimpleOn_minorant") <;> assumption

#print axioms recovered_25
alias «lintegral_le_of_isNonnegativeSimpleFunctionOn_minorized» := recovered_25

lemma recovered_26 {n : ℕ}
    {Ω t : Set (Fin n → ℝ)} (ht : MeasurableSet t) (htΩ : t ⊆ Ω)
    (φ : MeasureTheory.SimpleFunc (Fin n → ℝ) NNReal) :
    IsNonnegativeSimpleFunctionOn Ω
      (fun x => ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x) := by
  first
  | exact _root_.MeasureTheory.SimpleFunc.isNNRealSimpleOn_restrict
  | exact _root_.MeasureTheory.SimpleFunc.isNNRealSimpleOn_restrict (n := n) (Ω := Ω) (t := t) (ht := ht) (htΩ := htΩ) (φ := φ)
  | solve | apply _root_.MeasureTheory.SimpleFunc.isNNRealSimpleOn_restrict <;> assumption
  | solve | symm; apply _root_.MeasureTheory.SimpleFunc.isNNRealSimpleOn_restrict <;> assumption

#print axioms recovered_26
alias «isNonnegativeSimpleFunctionOn_of_restricted_nnreal_simpleFunc» := recovered_26

theorem recovered_27 {n : ℕ}
    (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal)
    (hΩ : MeasureTheory.NullMeasurableSet Ω MeasureTheory.volume)
    (hf : AEMeasurable f (MeasureTheory.volume.restrict Ω)) :
    lebesgueIntegralNonneg Ω f = lebesgueIntegralNonnegSup Ω f := by
  first
  | exact _root_.MeasureTheory.setLIntegral_eq_simpleMinorantLIntegral
  | exact _root_.MeasureTheory.setLIntegral_eq_simpleMinorantLIntegral (n := n) (Ω := Ω) (f := f) (hΩ := hΩ) (hf := hf)
  | solve | apply _root_.MeasureTheory.setLIntegral_eq_simpleMinorantLIntegral <;> assumption
  | solve | symm; apply _root_.MeasureTheory.setLIntegral_eq_simpleMinorantLIntegral <;> assumption

#print axioms recovered_27
alias «lebesgueIntegralNonneg_eq_iSup_simple» := recovered_27

lemma recovered_28 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : MeasurableSet Ω) (g : (Fin n → ℝ) → ENNReal) :
    lebesgueIntegralNonneg Ω g
      = ∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  first
  | exact _root_.helperForTheorem_8_1_subtypeIntegral_repr
  | exact _root_.helperForTheorem_8_1_subtypeIntegral_repr (n := n) (Ω := Ω) (hΩ := hΩ) (g := g)
  | solve | apply _root_.helperForTheorem_8_1_subtypeIntegral_repr <;> assumption
  | solve | symm; apply _root_.helperForTheorem_8_1_subtypeIntegral_repr <;> assumption

#print axioms recovered_28
alias «helperForTheorem_8_1_subtypeIntegral_repr» := recovered_28

lemma recovered_29 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone (fun k => fun x : Ω => f k x) := by
  intro i j hij x
  exact (hmono x.1 x.2) hij

/-  Helper for Theorem 8.1: monotonicity of subtype integrals for a pointwise monotone sequence. -/

#print axioms recovered_29
alias «helperForTheorem_8_1_subtypePointwiseMonotone» := recovered_29

lemma recovered_30 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    Monotone
      (fun k =>
        ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  intro i j hij
  exact MeasureTheory.lintegral_mono
    ((helperForTheorem_8_1_subtypePointwiseMonotone f hmono) hij)

/-  Helper for Theorem 8.1: subtype-domain monotone convergence identity. -/

#print axioms recovered_30
alias «helperForTheorem_8_1_subtypeIntegral_monotone» := recovered_30

lemma recovered_31 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : ℕ → (Fin n → ℝ) → ENNReal)
    (hf_meas : ∀ n, Measurable (fun x : Ω => f n x))
    (hmono : ∀ x ∈ Ω, Monotone (fun k => f k x)) :
    ∫⁻ x : Ω, (⨆ k, f k x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) =
      ⨆ k, ∫⁻ x : Ω, f k x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  exact MeasureTheory.lintegral_iSup hf_meas
    (helperForTheorem_8_1_subtypePointwiseMonotone f hmono)

/-  Theorem 8.1 (Lebesgue monotone convergence theorem): if `Ω ⊆ ℝ^n` is measurable and
`f : ℕ → (Fin n → ℝ) → ENNReal` is pointwise monotone on `Ω` (so `f 0, f 1, ...` models
`f₁, f₂, ...`), then the restricted integrals are monotone and
`∫_Ω (⨆ n, f n) = ⨆ n, ∫_Ω f n`. -/

#print axioms recovered_31
alias «helperForTheorem_8_1_subtype_mct_identity» := recovered_31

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
  | exact _root_.lebesgue_monotone_convergence (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (hf_meas := hf_meas) (hmono := hmono)
  | solve | apply _root_.lebesgue_monotone_convergence <;> assumption
  | solve | symm; apply _root_.lebesgue_monotone_convergence <;> assumption

#print axioms recovered_32
alias «lebesgue_monotone_convergence» := recovered_32

lemma recovered_33
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    ∀ k : ℕ, Measurable (fun x : Ω => g (k + 1) x) := by
  intro k
  simpa using hg k

/-  Helper for Theorem 8.2: the shifted pointwise series is measurable. -/

#print axioms recovered_33
alias «helperForTheorem_8_2_shiftedFamily_measurable» := recovered_33

lemma recovered_34
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    Measurable (fun x : Ω => ∑' k : ℕ, g (k + 1) x) := by
  first
  | exact _root_.Measurable.ennreal_tsum
  | exact _root_.Measurable.ennreal_tsum (n := n) (Ω := Ω) (g := g) (hg := hg)
  | solve | apply _root_.Measurable.ennreal_tsum <;> assumption
  | solve | symm; apply _root_.Measurable.ennreal_tsum <;> assumption

#print axioms recovered_34
alias «helperForTheorem_8_2_tsum_measurable» := recovered_34

lemma recovered_35
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    ∀ k : ℕ,
      AEMeasurable (fun x : Ω => g (k + 1) x)
        (MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  intro k
  exact (helperForTheorem_8_2_shiftedFamily_measurable g hg k).aemeasurable

/-  Helper for Theorem 8.2: lintegral of the shifted series equals the series of lintegrals. -/

#print axioms recovered_35
alias «helperForTheorem_8_2_shiftedFamily_aemeasurable» := recovered_35

lemma recovered_36
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (g : ℕ → Ω → ENNReal)
    (hg : ∀ k : ℕ, Measurable (g (k + 1))) :
    (∫⁻ x : Ω, (∑' k : ℕ, g (k + 1) x)
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) =
      ∑' k : ℕ, ∫⁻ x : Ω, g (k + 1) x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) := by
  exact MeasureTheory.lintegral_tsum
    (helperForTheorem_8_2_shiftedFamily_aemeasurable g hg)

/-  Theorem 8.2: for a measurable set `Ω ⊆ ℝ^n` and measurable
`g_n : Ω → [0,∞]`, define `G(x) = ∑' n, g (n + 1) x` (series indexed by `n ≥ 1`).
Then `G` is measurable and integrating `G` over `Ω` equals the sum of the integrals
of the `g_n`, with values in `[0,∞]`. -/

#print axioms recovered_36
alias «helperForTheorem_8_2_lintegral_tsum» := recovered_36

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
  | exact _root_.lintegral_tsum_subtype_eq_tsum_lintegral_subtype (n := n) (Ω := Ω) (hΩ := hΩ) (g := g) (hg := hg)
  | solve | apply _root_.lintegral_tsum_subtype_eq_tsum_lintegral_subtype <;> assumption
  | solve | symm; apply _root_.lintegral_tsum_subtype_eq_tsum_lintegral_subtype <;> assumption

#print axioms recovered_37
alias «lintegral_tsum_subtype_eq_tsum_lintegral_subtype» := recovered_37

theorem recovered_38
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {f : Ω → ENNReal}
    (hf : Measurable f) (hfin : (∫⁻ ω, f ω ∂μ) < ⊤) :
    ∀ᵐ ω ∂μ, f ω < ⊤ := by
  first
  | exact _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top
  | exact _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top (Ω := Ω) (μ := μ) (f := f) (hf := hf) (hfin := hfin)
  | solve | apply _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top <;> assumption
  | solve | symm; apply _root_.proposition_8_4_ae_lt_top_of_lintegral_lt_top <;> assumption

#print axioms recovered_38
alias «proposition_8_4_ae_lt_top_of_lintegral_lt_top» := recovered_38

theorem recovered_39
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω) {f : Ω → ENNReal}
    (hf : Measurable f)
    (hfin :
      (∫⁻ x : Ω, f x
        ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) < ⊤) :
    ∀ᵐ x : Ω ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))), f x < ⊤ := by
  first
  | exact _root_.lemma_8_7_ae_lt_top_on_measurable_set
  | exact _root_.lemma_8_7_ae_lt_top_on_measurable_set (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (hf := hf) (hfin := hfin)
  | solve | apply _root_.lemma_8_7_ae_lt_top_on_measurable_set <;> assumption
  | solve | symm; apply _root_.lemma_8_7_ae_lt_top_on_measurable_set <;> assumption

#print axioms recovered_39
alias «lemma_8_7_ae_lt_top_on_measurable_set» := recovered_39

theorem recovered_40
    {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : MeasurableSet Ω)
    {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Ω, (f x + g x) ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ))) ≥
      (∫⁻ x : Ω, f x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) +
        (∫⁻ x : Ω, g x ∂(MeasureTheory.volume.comap ((↑) : Ω → (Fin n → ℝ)))) := by
  first
  | exact _root_.proposition_8_5_lintegral_add_ge
  | exact _root_.proposition_8_5_lintegral_add_ge (n := n) (Ω := Ω) (hΩ := hΩ) (f := f) (g := g) (hf := hf) (hg := hg)
  | solve | apply _root_.proposition_8_5_lintegral_add_ge <;> assumption
  | solve | symm; apply _root_.proposition_8_5_lintegral_add_ge <;> assumption

#print axioms recovered_40
alias «proposition_8_5_lintegral_add_ge» := recovered_40

theorem recovered_41
    {n : ℕ} (Ω : ℕ → Set (Fin n → ℝ))
    (hmeas : ∀ k : ℕ, MeasurableSet (Ω k))
    (hsum : (∑' k : ℕ, MeasureTheory.volume (Ω k)) < ⊤) :
    MeasureTheory.volume (⋂ N : ℕ, ⋃ k ≥ N, Ω k) = 0 := by
  first
  | exact _root_.lemma_8_8_borel_cantelli
  | exact _root_.lemma_8_8_borel_cantelli (n := n) (Ω := Ω) (hmeas := hmeas) (hsum := hsum)
  | solve | apply _root_.lemma_8_8_borel_cantelli <;> assumption
  | solve | symm; apply _root_.lemma_8_8_borel_cantelli <;> assumption

#print axioms recovered_41
alias «lemma_8_8_borel_cantelli» := recovered_41

lemma recovered_42
    {x : ℝ}
    (h : ∃ aq : ℕ × ℕ, 0 < aq.2 ∧ x = (aq.1 : ℝ) / (aq.2 : ℝ)) :
    x ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases h with ⟨⟨a, q⟩, hq, rfl⟩
  refine ⟨(a : ℚ) / q, ?_⟩
  simp [Rat.cast_div]

/-  Helper for Proposition 8.6: for `x ∈ [0,1]`, admissible pairs with denominator bounded by `N`
form a finite set. -/

#print axioms recovered_42
alias «helperForProposition_8_6_rational_of_exists_exact_ratio» := recovered_42

lemma recovered_43
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} :
    ({aq : ℕ × ℕ |
      0 < aq.1 ∧ 0 < aq.2 ∧ aq.2 ≤ N ∧
      |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}).Finite := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.finite_rationalApproximation_pairs_of_denominator_le")
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.finite_rationalApproximation_pairs_of_denominator_le") (p := p) (c := c) (x := x) (hp := hp) (hc := hc) (hx01 := hx01) (N := N)
  | solve | apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.finite_rationalApproximation_pairs_of_denominator_le") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.finite_rationalApproximation_pairs_of_denominator_le") <;> assumption

#print axioms recovered_43
alias «helperForProposition_8_6_finite_pairs_if_denominator_bounded» := recovered_43

lemma recovered_44
    {p c x : ℝ} (hp : 2 < p) (hc : 0 < c) (hx01 : x ∈ Set.Icc (0 : ℝ) 1)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (hInf : Set.Infinite
      {aq : ℕ × ℕ |
        0 < aq.1 ∧ 0 < aq.2 ∧ |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}) :
    LiouvilleWith p x := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.liouvilleWith_of_infinite_rationalApproximation_pairs")
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.liouvilleWith_of_infinite_rationalApproximation_pairs") (p := p) (c := c) (x := x) (hp := hp) (hc := hc) (hx01 := hx01) (hx_nonrat := hx_nonrat) (hInf := hInf)
  | solve | apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.liouvilleWith_of_infinite_rationalApproximation_pairs") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.liouvilleWith_of_infinite_rationalApproximation_pairs") <;> assumption

#print axioms recovered_44
alias «helperForProposition_8_6_liouvilleWith_of_infinite_pairs_nonrational» := recovered_44

lemma recovered_45
    {p : ℝ} (hp : 2 < p) :
    MeasureTheory.volume {x : ℝ | LiouvilleWith p x} = 0 := by
  first
  | exact _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero
  | exact _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero (p := p) (hp := hp)
  | solve | apply _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero <;> assumption
  | solve | symm; apply _root_.helperForProposition_8_6_volume_setOf_liouvilleWith_zero <;> assumption

#print axioms recovered_45
alias «helperForProposition_8_6_volume_setOf_liouvilleWith_zero» := recovered_45

theorem recovered_46
    {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    MeasureTheory.volume
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          Set.Infinite
            {aq : ℕ × ℕ |
              0 < aq.1 ∧ 0 < aq.2 ∧
                |x - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ c / (aq.2 : ℝ) ^ p}} = 0 := by
  first
  | exact _root_.Real.volume_infinite_rationalApproximation_pairs_eq_zero
  | exact _root_.Real.volume_infinite_rationalApproximation_pairs_eq_zero (p := p) (c := c) (hp := hp) (hc := hc)
  | solve | apply _root_.Real.volume_infinite_rationalApproximation_pairs_eq_zero <;> assumption
  | solve | symm; apply _root_.Real.volume_infinite_rationalApproximation_pairs_eq_zero <;> assumption

#print axioms recovered_46
alias «proposition_8_6_measure_zero_of_infinitely_many_rational_approximations» := recovered_46

def recovered_47 (τ : ℝ) (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ

                                                                                         
            

example : @recovered_47 = (by first | exact @_root_.helperForTheorem_8_3_diophantineExponent | (apply _root_.helperForTheorem_8_3_diophantineExponent <;> assumption) | (intros; apply _root_.helperForTheorem_8_3_diophantineExponent <;> assumption)) := rfl
#print axioms recovered_47
abbrev helperForTheorem_8_3_diophantineExponent (τ : ℝ) (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ

                                                                                         
            

lemma recovered_48
    {τ τ' x : ℝ} (hτ : τ ≤ τ') :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent τ' x := by
  first
  | exact _root_.helperForTheorem_8_3_monotone_in_exponent
  | exact _root_.helperForTheorem_8_3_monotone_in_exponent (τ := τ) (τ' := τ') (x := x) (hτ := hτ)
  | solve | apply _root_.helperForTheorem_8_3_monotone_in_exponent <;> assumption
  | solve | symm; apply _root_.helperForTheorem_8_3_monotone_in_exponent <;> assumption

#print axioms recovered_48
alias «helperForTheorem_8_3_monotone_in_exponent» := recovered_48

lemma recovered_49
    {τ δ x : ℝ} (hδ : 0 ≤ δ) :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent (τ + δ) x := by
  intro hx
  have hle : τ ≤ τ + δ := by
    linarith
  exact helperForTheorem_8_3_monotone_in_exponent
    (τ := τ) (τ' := τ + δ) (x := x) hle hx

/-  Helper for Theorem 8.3: a Diophantine lower bound at exponent `τ` also gives one at
exponent `τ + 1`. -/

#print axioms recovered_49
alias «helperForTheorem_8_3_monotone_in_exponent_add_nonneg» := recovered_49

lemma recovered_50
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent (τ + 1) x := by
  intro hx
  have hnonneg_one : (0 : ℝ) ≤ 1 := by
    norm_num
  exact helperForTheorem_8_3_monotone_in_exponent_add_nonneg
    (τ := τ) (δ := 1) (x := x) hnonneg_one hx

/-  Helper for Theorem 8.3: strict exponent increase preserves the Diophantine lower-bound
property. -/

#print axioms recovered_50
alias «helperForTheorem_8_3_diophantineExponent_succ» := recovered_50

lemma recovered_51
    {τ τ' x : ℝ} (hτ : τ < τ') :
    helperForTheorem_8_3_diophantineExponent τ x →
      helperForTheorem_8_3_diophantineExponent τ' x := by
  intro hx
  exact helperForTheorem_8_3_monotone_in_exponent
    (τ := τ) (τ' := τ') (x := x) (le_of_lt hτ) hx

/-  Helper for Theorem 8.3: for natural denominators, the side condition `0 < q` is
equivalent to `q ≠ 0` in the Diophantine exponent formulation. -/

#print axioms recovered_51
alias «helperForTheorem_8_3_monotone_in_exponent_strict» := recovered_51

lemma recovered_52
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.Real.hasDiophantineExponent_iff_ne_zero
  | exact _root_.Real.hasDiophantineExponent_iff_ne_zero (τ := τ) (x := x)
  | solve | apply _root_.Real.hasDiophantineExponent_iff_ne_zero <;> assumption
  | solve | symm; apply _root_.Real.hasDiophantineExponent_iff_ne_zero <;> assumption

#print axioms recovered_52
alias «helperForTheorem_8_3_diophantineExponent_iff_denominator_ne_zero» := recovered_52

lemma recovered_53
    {τ x : ℝ} :
    helperForTheorem_8_3_diophantineExponent τ x →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| > c / (q : ℝ) ^ τ := by
  first
  | exact _root_.Real.HasDiophantineExponent.exists_strict_bound
  | exact _root_.Real.HasDiophantineExponent.exists_strict_bound (τ := τ) (x := x)
  | solve | apply _root_.Real.HasDiophantineExponent.exists_strict_bound <;> assumption
  | solve | symm; apply _root_.Real.HasDiophantineExponent.exists_strict_bound <;> assumption

#print axioms recovered_53
alias «helperForTheorem_8_3_diophantineExponent_strict_of_non_strict» := recovered_53

def recovered_54 (x : ℝ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
      |x - (a : ℝ) / (q : ℝ)| > C / (Int.natAbs q : ℝ) ^ p

                                                                                   
                                   

example : @recovered_54 = (by first | exact @_root_.IsDiophantineReal | (apply _root_.IsDiophantineReal <;> assumption) | (intros; apply _root_.IsDiophantineReal <;> assumption)) := rfl
#print axioms recovered_54
abbrev IsDiophantineReal (x : ℝ) : Prop :=
  ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
      |x - (a : ℝ) / (q : ℝ)| > C / (Int.natAbs q : ℝ) ^ p

                                                                                   
                                   

lemma recovered_55
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
        |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p := by
  rcases hx with ⟨p, C, hp, hC, hbound⟩
  refine ⟨p, C, hp, hC, ?_⟩
  intro q hq a
  exact le_of_lt (hbound q hq a)

/-  Helper for Theorem 8.3: non-strict integer-denominator Diophantine bounds imply
`IsDiophantineReal` after shrinking the constant. -/

#print axioms recovered_55
alias «helperForTheorem_8_3_exists_non_strict_parameters_of_IsDiophantineReal» := recovered_55

lemma recovered_56
    {x : ℝ}
    (hx : ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
        |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p) :
    IsDiophantineReal x := by
  rcases hx with ⟨p, C, hp, hC, hbound⟩
  have hC_half_pos : 0 < C / 2 := by
    linarith
  refine ⟨p, C / 2, hp, hC_half_pos, ?_⟩
  intro q hq a
  have hnatAbs_pos : 0 < Int.natAbs q := Int.natAbs_pos.2 hq
  have hnatAbs_real_pos : (0 : ℝ) < (Int.natAbs q : ℝ) := by
    exact_mod_cast hnatAbs_pos
  have hpow_pos : (0 : ℝ) < (Int.natAbs q : ℝ) ^ p := by
    exact Real.rpow_pos_of_pos hnatAbs_real_pos p
  have hhalf_lt :
      (C / 2) / (Int.natAbs q : ℝ) ^ p < C / (Int.natAbs q : ℝ) ^ p := by
    have hC_half_lt : C / 2 < C := by
      linarith
    exact div_lt_div_of_pos_right hC_half_lt hpow_pos
  exact lt_of_lt_of_le hhalf_lt (hbound q hq a)

/-  Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to the existence of
positive-parameter non-strict integer-denominator Diophantine bounds. -/

#print axioms recovered_56
alias «helperForTheorem_8_3_isDiophantineReal_of_exists_non_strict_parameters» := recovered_56

lemma recovered_57
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
        ∀ q : ℤ, q ≠ 0 → ∀ a : ℤ,
          |x - (a : ℝ) / (q : ℝ)| ≥ C / (Int.natAbs q : ℝ) ^ p := by
  first
  | exact _root_.Real.isDiophantine_iff_exists_non_strict_bound
  | exact _root_.Real.isDiophantine_iff_exists_non_strict_bound (x := x)
  | solve | apply _root_.Real.isDiophantine_iff_exists_non_strict_bound <;> assumption
  | solve | symm; apply _root_.Real.isDiophantine_iff_exists_non_strict_bound <;> assumption

#print axioms recovered_57
alias «helperForTheorem_8_3_isDiophantineReal_iff_exists_non_strict_parameters» := recovered_57

lemma recovered_58
    (a q : ℤ) (hq : q ≠ 0) :
    ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ) = (a : ℝ) / (q : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.signed_numerator_div_natAbs")
  | exact (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.signed_numerator_div_natAbs") (a := a) (q := q) (hq := hq)
  | solve | apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.signed_numerator_div_natAbs") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.NumberTheory.DiophantineApproximation.0.Real.signed_numerator_div_natAbs") <;> assumption

#print axioms recovered_58
alias «helperForTheorem_8_3_signed_numerator_div_natAbs_eq_div_int» := recovered_58

lemma recovered_59
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ τ : ℝ, 0 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  rcases hx with ⟨τ, C, hτ_pos, hC_pos, hbound⟩
  refine ⟨τ, hτ_pos, ?_⟩
  refine ⟨C, hC_pos, ?_⟩
  intro p q hq_pos
  have hq_int_ne : (q : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hq_pos)
  have hbound_int :
      |x - (p : ℝ) / ((q : ℤ) : ℝ)| > C / ((Int.natAbs (q : ℤ) : ℕ) : ℝ) ^ τ := by
    simpa using hbound (q : ℤ) hq_int_ne p
  have hbound_nat : |x - (p : ℝ) / (q : ℝ)| > C / (q : ℝ) ^ τ := by
    simpa [Int.natAbs_natCast] using hbound_int
  exact le_of_lt hbound_nat

/-  Helper for Theorem 8.3: a positive-exponent natural-denominator Diophantine
lower bound implies `IsDiophantineReal`. -/

#print axioms recovered_59
alias «helperForTheorem_8_3_exists_exponent_with_diophantineExponent_of_IsDiophantineReal» := recovered_59

lemma recovered_60
    {x τ : ℝ} (hτ : 0 < τ)
    (hx : helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  rcases helperForTheorem_8_3_diophantineExponent_strict_of_non_strict
      (τ := τ) (x := x) hx with ⟨C, hC_pos, hstrict⟩
  refine ⟨τ, C, hτ, hC_pos, ?_⟩
  intro q hq a
  have hnatAbs_pos : 0 < Int.natAbs q := Int.natAbs_pos.2 hq
  have hstrict_natAbs :
      |x - ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ)| >
        C / (Int.natAbs q : ℝ) ^ τ := by
    exact hstrict (a * Int.sign q) (Int.natAbs q) hnatAbs_pos
  have hrewrite :
      ((a * Int.sign q : ℤ) : ℝ) / (Int.natAbs q : ℝ) = (a : ℝ) / (q : ℝ) := by
    exact helperForTheorem_8_3_signed_numerator_div_natAbs_eq_div_int a q hq
  rw [← hrewrite]
  exact hstrict_natAbs

/-  Helper for Theorem 8.3: a natural-denominator Diophantine lower bound at an exponent
strictly greater than `1` implies `IsDiophantineReal`. -/

#print axioms recovered_60
alias «helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent» := recovered_60

lemma recovered_61
    {x τ : ℝ} (hτ : 1 < τ)
    (hx : helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one
  | exact _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one (x := x) (τ := τ) (hτ := hτ) (hx := hx)
  | solve | apply _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one <;> assumption
  | solve | symm; apply _root_.helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one <;> assumption

#print axioms recovered_61
alias «helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one» := recovered_61

lemma recovered_62
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 0 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.Real.isDiophantine_iff_exists_positive_exponent
  | exact _root_.Real.isDiophantine_iff_exists_positive_exponent (x := x)
  | solve | apply _root_.Real.isDiophantine_iff_exists_positive_exponent <;> assumption
  | solve | symm; apply _root_.Real.isDiophantine_iff_exists_positive_exponent <;> assumption

#print axioms recovered_62
alias «helperForTheorem_8_3_isDiophantineReal_iff_exists_positive_exponent» := recovered_62

lemma recovered_63
    {x : ℝ} (hx : IsDiophantineReal x) :
    ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  rcases helperForTheorem_8_3_exists_exponent_with_diophantineExponent_of_IsDiophantineReal hx with
    ⟨τ, hτ_pos, hτ_bound⟩
  refine ⟨τ + 1, ?_, ?_⟩
  · linarith
  · exact helperForTheorem_8_3_diophantineExponent_succ (τ := τ) (x := x) hτ_bound

/-  Helper for Theorem 8.3: existence of a strict-`> 1` natural-denominator
Diophantine lower bound implies `IsDiophantineReal`. -/

#print axioms recovered_63
alias «helperForTheorem_8_3_exists_exponent_gt_one_of_IsDiophantineReal» := recovered_63

lemma recovered_64
    {x : ℝ}
    (hx : ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) :
    IsDiophantineReal x := by
  rcases hx with ⟨τ, hτ_one, hτ_bound⟩
  exact helperForTheorem_8_3_isDiophantineReal_of_diophantineExponent_gt_one hτ_one hτ_bound

/-  Helper for Theorem 8.3: `IsDiophantineReal` is equivalent to existence of a
natural-denominator Diophantine lower bound at an exponent `> 1`. -/

#print axioms recovered_64
alias «helperForTheorem_8_3_isDiophantineReal_of_exists_exponent_gt_one» := recovered_64

lemma recovered_65
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.Real.isDiophantine_iff_exists_exponent_gt_one
  | exact _root_.Real.isDiophantine_iff_exists_exponent_gt_one (x := x)
  | solve | apply _root_.Real.isDiophantine_iff_exists_exponent_gt_one <;> assumption
  | solve | symm; apply _root_.Real.isDiophantine_iff_exists_exponent_gt_one <;> assumption

#print axioms recovered_65
alias «helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one» := recovered_65

lemma recovered_66
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x := by
  filter_upwards [hae] with x hx
  exact (helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one (x := x)).1 hx

/-  Helper for Theorem 8.3: if almost every point admits an exponent `τ > 1` with a
natural-denominator Diophantine lower bound, then `IsDiophantineReal` holds
almost everywhere. -/

#print axioms recovered_66
alias «helperForTheorem_8_3_ae_exists_exponent_gt_one_of_ae_isDiophantineReal» := recovered_66

lemma recovered_67
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  filter_upwards [hae] with x hx
  exact (helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one (x := x)).2 hx

/-  Helper for Theorem 8.3: almost-everywhere `IsDiophantineReal` is equivalent to
almost-everywhere existence of an exponent `τ > 1` with the natural-denominator
Diophantine lower bound. -/

#print axioms recovered_67
alias «helperForTheorem_8_3_ae_isDiophantineReal_of_ae_exists_exponent_gt_one» := recovered_67

lemma recovered_68
    : (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ↔
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          ∃ τ : ℝ, 1 < τ ∧ helperForTheorem_8_3_diophantineExponent τ x) := by
  first
  | exact _root_.helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one
  | solve | apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one <;> assumption
  | solve | symm; apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one <;> assumption

#print axioms recovered_68
alias «helperForTheorem_8_3_ae_isDiophantineReal_iff_ae_exists_exponent_gt_one» := recovered_68

lemma recovered_69
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant (x := x)
  | solve | apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant <;> assumption
  | solve | symm; apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant <;> assumption

#print axioms recovered_69
alias «helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one_and_constant» := recovered_69

lemma recovered_70
    {x : ℝ} :
    IsDiophantineReal x ↔
      ∃ τ c : ℝ, 1 < τ ∧ 0 < c ∧
        ∀ p : ℤ, ∀ q : ℕ, q ≠ 0 →
          |x - (p : ℝ) / (q : ℝ)| ≥ c / (q : ℝ) ^ τ := by
  first
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero
  | exact _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero (x := x)
  | solve | apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero <;> assumption
  | solve | symm; apply _root_.isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero <;> assumption

#print axioms recovered_70
alias «helperForTheorem_8_3_isDiophantineReal_iff_exists_exponent_gt_one_and_constant_ne_zero» := recovered_70

lemma recovered_71
    {τ : ℝ} :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.MeasureTheory.ae_iff
  | exact _root_.MeasureTheory.ae_iff (τ := τ)
  | solve | apply _root_.MeasureTheory.ae_iff <;> assumption
  | solve | symm; apply _root_.MeasureTheory.ae_iff <;> assumption

#print axioms recovered_71
alias «helperForTheorem_8_3_ae_iff_volume_complement_zero» := recovered_71

lemma recovered_72
    {τ : ℝ}
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_of_volume_complement_zero
  | exact _root_.helperForTheorem_8_3_ae_of_volume_complement_zero (τ := τ) (hnull := hnull)
  | solve | apply _root_.helperForTheorem_8_3_ae_of_volume_complement_zero <;> assumption
  | solve | symm; apply _root_.helperForTheorem_8_3_ae_of_volume_complement_zero <;> assumption

#print axioms recovered_72
alias «helperForTheorem_8_3_ae_of_volume_complement_zero» := recovered_72

lemma recovered_73
    {τ : ℝ}
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  exact (helperForTheorem_8_3_ae_iff_volume_complement_zero (τ := τ)).1 hae
#print axioms recovered_73
alias «helperForTheorem_8_3_volume_complement_zero_of_ae» := recovered_73

lemma recovered_74
    {τ : ℝ}
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) := by
  refine ⟨hnull, ?_⟩
  exact helperForTheorem_8_3_ae_of_volume_complement_zero (τ := τ) hnull
#print axioms recovered_74
alias «helperForTheorem_8_3_full_measure_pair_of_volume_complement_zero» := recovered_74

lemma recovered_75
    {τ : ℝ} :
    (MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  constructor
  · intro hpair
    exact hpair.1
  · intro hnull
    exact helperForTheorem_8_3_full_measure_pair_of_volume_complement_zero (τ := τ) hnull
#print axioms recovered_75
alias «helperForTheorem_8_3_full_measure_pair_iff_volume_complement_zero» := recovered_75
end Section02
end Chap08



end Recovery_F_29f4e14c30d0a9002bb95492
