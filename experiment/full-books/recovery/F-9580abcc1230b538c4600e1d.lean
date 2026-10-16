import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section01_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9580abcc1230b538c4600e1d




section Chap08
section Section01

/-  Pointwise sum of two non-negative simple functions on `Ω`. -/

noncomputable def NonnegSimpleFunction.recovered_0 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) : NonnegSimpleFunction Ω :=
  ⟨(fun x : Ω => f.1 x + g.1 x),
    ⟨IsSimpleFunction.add f.2.1 g.2.1,
      fun x : Ω => add_nonneg (f.2.2 x) (g.2.2 x)⟩⟩

/-  Proposition 8.1.2: for non-negative simple functions `f, g : Ω → ℝ`, the integral is
additive: `∫_Ω (f + g) dm = ∫_Ω f dm + ∫_Ω g dm`. -/

example : @NonnegSimpleFunction.recovered_0 = @_root_.NonnegSimpleFunction.add := rfl
#print axioms NonnegSimpleFunction.recovered_0

theorem recovered_1 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) :
    lebesgueIntegralNonnegSimple (NonnegSimpleFunction.add f g) =
      lebesgueIntegralNonnegSimple f + lebesgueIntegralNonnegSimple g := by
  first
  | exact _root_.lebesgueIntegralNonnegSimple_add
  | solve | apply _root_.lebesgueIntegralNonnegSimple_add <;> assumption

#print axioms recovered_1

noncomputable def NonnegSimpleFunction.recovered_2 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (c : ℝ) (hc : 0 ≤ c) (f : NonnegSimpleFunction Ω) : NonnegSimpleFunction Ω :=
  ⟨(fun x : Ω => c * f.1 x),
    ⟨IsSimpleFunction.const_mul f.2.1 c, fun x : Ω => mul_nonneg hc (f.2.2 x)⟩⟩

/-  Proposition 8.1.3: if `f : Ω → ℝ` is a non-negative simple function and `c > 0`,
then the integral scales linearly: `∫_Ω (c f) dm = c ∫_Ω f dm`. -/

example : @NonnegSimpleFunction.recovered_2 = @_root_.NonnegSimpleFunction.constMul := rfl
#print axioms NonnegSimpleFunction.recovered_2

theorem recovered_3 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f : NonnegSimpleFunction Ω) {c : ℝ} (hc : 0 < c) :
    lebesgueIntegralNonnegSimple (NonnegSimpleFunction.constMul c (le_of_lt hc) f) =
      ENNReal.ofReal c * lebesgueIntegralNonnegSimple f := by
  first
  | exact _root_.lebesgueIntegralNonnegSimple_constMul
  | solve | apply _root_.lebesgueIntegralNonnegSimple_constMul <;> assumption

#print axioms recovered_3

lemma recovered_4 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) :
    IsSimpleFunction Ω (fun x : Ω => g.1 x - f.1 x) := by
  first
  | exact _root_.helperForProposition_8_1_4_difference_isSimple
  | solve | apply _root_.helperForProposition_8_1_4_difference_isSimple <;> assumption

#print axioms recovered_4

lemma recovered_5 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) (hfg : ∀ x : Ω, f.1 x ≤ g.1 x) :
    ∀ x : Ω, 0 ≤ g.1 x - f.1 x := by
  first
  | exact _root_.helperForProposition_8_1_4_difference_nonneg
  | solve | apply _root_.helperForProposition_8_1_4_difference_nonneg <;> assumption

#print axioms recovered_5

noncomputable def recovered_6 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) (hfg : ∀ x : Ω, f.1 x ≤ g.1 x) :
    NonnegSimpleFunction Ω :=
  ⟨(fun x : Ω => g.1 x - f.1 x),
    ⟨helperForProposition_8_1_4_difference_isSimple f g,
      helperForProposition_8_1_4_difference_nonneg f g hfg⟩⟩

/-  Helper for Proposition 8.1.4: `f + (g - f) = g` as non-negative simple functions. -/

example : @recovered_6 = @_root_.helperForProposition_8_1_4_difference := rfl
#print axioms recovered_6

lemma recovered_7 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) (hfg : ∀ x : Ω, f.1 x ≤ g.1 x) :
    NonnegSimpleFunction.add f (helperForProposition_8_1_4_difference f g hfg) = g := by
  first
  | exact _root_.helperForProposition_8_1_4_add_difference_eq
  | solve | apply _root_.helperForProposition_8_1_4_add_difference_eq <;> assumption

#print axioms recovered_7

theorem recovered_8 {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (f g : NonnegSimpleFunction Ω) (hfg : ∀ x : Ω, f.1 x ≤ g.1 x) :
    lebesgueIntegralNonnegSimple f ≤ lebesgueIntegralNonnegSimple g := by
  first
  | exact _root_.lebesgueIntegralNonnegSimple_mono
  | solve | apply _root_.lebesgueIntegralNonnegSimple_mono <;> assumption

#print axioms recovered_8

def recovered_9 {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (Ω : Set α) (P : α → Prop) : Prop :=
  ∃ N : Set α, N ⊆ Ω ∧ MeasurableSet N ∧ μ N = 0 ∧ ∀ ⦃x : α⦄, x ∈ Ω \ N → P x

/-  Helper for Proposition 8.2: almost-everywhere vanishing gives a null nonzero set. -/

example : @recovered_9 = @_root_.HoldsForAlmostEverywhereOn := rfl
#print axioms recovered_9

lemma recovered_10 {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ENNReal} (hAe : f =ᵐ[μ] 0) :
    μ {x | f x ≠ 0} = 0 := by
  first
  | exact _root_.helperForProposition_8_2_nonzeroSetNull_of_aeEqZero
  | solve | apply _root_.helperForProposition_8_2_nonzeroSetNull_of_aeEqZero <;> assumption

#print axioms recovered_10

lemma recovered_11 {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ENNReal} (hf : Measurable f) :
    (f =ᵐ[μ] 0) → HoldsForAlmostEverywhereOn μ Set.univ (fun x => f x = 0) := by
  first
  | exact _root_.helperForProposition_8_2_holdsOnUniv_of_aeEqZero
  | solve | apply _root_.helperForProposition_8_2_holdsOnUniv_of_aeEqZero <;> assumption

#print axioms recovered_11

lemma recovered_12 {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ENNReal} :
    HoldsForAlmostEverywhereOn μ Set.univ (fun x => f x = 0) → (f =ᵐ[μ] 0) := by
  first
  | exact _root_.helperForProposition_8_2_aeEqZero_of_holdsOnUniv
  | solve | apply _root_.helperForProposition_8_2_aeEqZero_of_holdsOnUniv <;> assumption

#print axioms recovered_12

lemma recovered_13 {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ENNReal} (hf : Measurable f) :
    HoldsForAlmostEverywhereOn μ Set.univ (fun x => f x = 0) ↔ (f =ᵐ[μ] 0) := by
  first
  | exact _root_.helperForProposition_8_2_holdsOnUniv_iff_aeEqZero
  | solve | apply _root_.helperForProposition_8_2_holdsOnUniv_iff_aeEqZero <;> assumption

#print axioms recovered_13

theorem recovered_14
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {f : α → ENNReal}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂ μ) = 0 ↔ f =ᵐ[μ] 0 := by
  first
  | exact _root_.proposition_8_2_lintegral_eq_zero_iff_holdsForAlmostEverywhereOn
  | solve | apply _root_.proposition_8_2_lintegral_eq_zero_iff_holdsForAlmostEverywhereOn <;> assumption

#print axioms recovered_14
end Section01
end Chap08



end Recovery_F_9580abcc1230b538c4600e1d
