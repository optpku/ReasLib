import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section05
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_182ead9c41855e6d8ff8b92e



open MeasureTheory

section Chap08
section Section05

/-  Helper for Theorem 8.6: absolute integrability of a real-valued function on `ℝ²`
implies its integrability. -/

lemma recovered_0
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    Integrable f := by
  first
  | exact _root_.helperForTheorem_8_6_integrable_of_absIntegrable
  | solve | apply _root_.helperForTheorem_8_6_integrable_of_absIntegrable <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) := by
  first
  | exact _root_.helperForTheorem_8_6_sections_and_outer_integrable
  | solve | apply _root_.helperForTheorem_8_6_sections_and_outer_integrable <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f) :
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  first
  | exact _root_.helperForTheorem_8_6_fubini_equalities_for_f
  | solve | apply _root_.helperForTheorem_8_6_fubini_equalities_for_f <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : ℝ × ℝ → ℝ)
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  first
  | exact _root_.helperForTheorem_8_6_tonelli_equalities_for_abs
  | solve | apply _root_.helperForTheorem_8_6_tonelli_equalities_for_abs <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  first
  | exact _root_.fubini_tonelli_absolutely_integrable_R2
  | solve | apply _root_.fubini_tonelli_absolutely_integrable_R2 <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
  first
  | exact _root_.fubini_theorem_R2
  | solve | apply _root_.fubini_theorem_R2 <;> assumption

#print axioms recovered_5
end Section05
end Chap08



end Recovery_F_182ead9c41855e6d8ff8b92e
