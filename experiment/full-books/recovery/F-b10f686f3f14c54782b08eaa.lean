import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b10f686f3f14c54782b08eaa



section Chap08
section Section04

/-  Tao's book-level predicate asserting that `f` is Riemann integrable on a bounded interval `I`. -/

def recovered_0 (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn f I MeasureTheory.volume

/-  The Riemann integral of `f` over a bounded interval `I`. -/

example : @recovered_0 = @_root_.TaoRiemannIntegrableOn := rfl
#print axioms recovered_0

noncomputable def recovered_1 (I : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in I, f x ∂ MeasureTheory.volume

/-  Helper for Proposition 8.13: unpacking `TaoRiemannIntegrableOn` yields `IntegrableOn`. -/

example : @recovered_1 = @_root_.riemannIntegralOn := rfl
#print axioms recovered_1

lemma recovered_2
    {I : Set ℝ} {f : ℝ → ℝ} (hriemann : TaoRiemannIntegrableOn I f) :
    MeasureTheory.IntegrableOn f I MeasureTheory.volume := by
  first
  | exact _root_.helperForProposition_8_13_integrableOn_of_riemann
  | solve | apply _root_.helperForProposition_8_13_integrableOn_of_riemann <;> assumption

#print axioms recovered_2

lemma recovered_3
    {I : Set ℝ} {f : ℝ → ℝ} (hriemann : TaoRiemannIntegrableOn I f) :
    AEMeasurable f (MeasureTheory.volume.restrict I) := by
  first
  | exact _root_.helperForProposition_8_13_aemeasurable_of_riemann
  | solve | apply _root_.helperForProposition_8_13_aemeasurable_of_riemann <;> assumption

#print axioms recovered_3

theorem recovered_4
    {I : Set ℝ} (hinterval : Set.OrdConnected I) (hbounded : Bornology.IsBounded I)
    {f : ℝ → ℝ} (hriemann : TaoRiemannIntegrableOn I f) :
    AEMeasurable f (MeasureTheory.volume.restrict I) ∧
      MeasureTheory.IntegrableOn f I MeasureTheory.volume ∧
      (∫ x in I, f x ∂ MeasureTheory.volume) = riemannIntegralOn I f := by
  first
  | exact _root_.proposition_8_13
  | solve | apply _root_.proposition_8_13 <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ)) = 0 := by
  first
  | exact _root_.helperForProposition_8_14_rationalRange_measure_zero
  | solve | apply _root_.helperForProposition_8_14_rationalRange_measure_zero <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict
      (Set.Icc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_8_14_ae_zero_on_interval
  | solve | apply _root_.helperForProposition_8_14_ae_zero_on_interval <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    MeasureTheory.IntegrableOn ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ)))
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
  first
  | exact _root_.helperForProposition_8_14_integrableOn
  | solve | apply _root_.helperForProposition_8_14_integrableOn <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    (∫ x in Set.Icc (0 : ℝ) 1, ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))) x
      ∂ MeasureTheory.volume) = 0 := by
  first
  | exact _root_.helperForProposition_8_14_integral_eq_zero
  | solve | apply _root_.helperForProposition_8_14_integral_eq_zero <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    let f : ℝ → ℝ := (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))
    MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) MeasureTheory.volume ∧
      (∫ x in Set.Icc (0 : ℝ) 1, f x ∂ MeasureTheory.volume) = 0 := by
  first
  | exact _root_.proposition_8_14
  | solve | apply _root_.proposition_8_14 <;> assumption

#print axioms recovered_9
end Section04
end Chap08



end Recovery_F_b10f686f3f14c54782b08eaa
