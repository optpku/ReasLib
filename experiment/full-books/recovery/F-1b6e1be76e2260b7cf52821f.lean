import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1b6e1be76e2260b7cf52821f







-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- This item is `source-facing` in the chapter conjugacy calculus. The `core/canonical` owner
declarations already live upstream in the project: Chapter 2 owns `infimal_convolution`, while
Definition 4.1 owns `conjugate_function` and its primal-space notation `f∗`. This file therefore
keeps the source theorem together with the minimal reusable owner-form companion, reusing those
owners directly. -/
recall infimal_convolution
recall conjugate_function

-- Semantic recall note: `conjugate_function` is the Chapter 4 owner for Fenchel conjugates on the
-- dual space `Module.Dual ℝ E`, while the postfix notation `f∗` is only the derived primal-space
-- pullback along `InnerProductSpace.toDualMap ℝ E`. The main labeled theorem therefore stays on
-- the owner-level dual surface.
-- Proof sketch: expand `conjugate_function (h₁ □ h₂)` using the definition of infimal
-- convolution, rewrite the pairing against `x = u + v`, and separate the resulting supremum into
-- the two conjugate suprema for `h₁` and `h₂`.
/-  Helper for Theorem 4.7: subtracting an indexed infimum from a finite real is the indexed
supremum of the pointwise subtractions. -/

lemma recovered_0 {ι : Sort*} (r : ℝ) (φ : ι → EReal) :
    ((r : EReal) - ⨅ i, φ i) = ⨆ i, ((r : EReal) - φ i) := by
  first
  | exact _root_.erealReal_sub_iInf_eq_iSup_sub
  | exact _root_.erealReal_sub_iInf_eq_iSup_sub (ι := ι) (r := r) (φ := φ)
  | solve | apply _root_.erealReal_sub_iInf_eq_iSup_sub <;> assumption

#print axioms recovered_0

lemma recovered_1
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥)
    (y : Module.Dual ℝ E) (u v : E) :
    (y (u + v) : EReal) - (h₁ u + h₂ v) =
      ((y u : EReal) - h₁ u) + ((y v : EReal) - h₂ v) := by
  first
  | exact _root_.infimalConvolutionConjugateIntegrand_eq_sum
  | exact _root_.infimalConvolutionConjugateIntegrand_eq_sum (h₁ := h₁) (h₂ := h₂) (hh₁_ne_bot := hh₁_ne_bot) (hh₂_ne_bot := hh₂_ne_bot) (y := y) (u := u) (v := v)
  | solve | apply _root_.infimalConvolutionConjugateIntegrand_eq_sum <;> assumption

#print axioms recovered_1

lemma recovered_2
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥)
    (y : Module.Dual ℝ E) :
    (⨆ x, ⨆ u, (y x : EReal) - (h₁ u + h₂ (x - u))) =
      ⨆ p : E × E, (((y p.1 : EReal) - h₁ p.1) + ((y p.2 : EReal) - h₂ p.2)) := by
  first
  | exact _root_.infimalConvolutionConjugate_iSup_eq_productObjective
  | exact _root_.infimalConvolutionConjugate_iSup_eq_productObjective (h₁ := h₁) (h₂ := h₂) (hh₁_ne_bot := hh₁_ne_bot) (hh₂_ne_bot := hh₂_ne_bot) (y := y)
  | solve | apply _root_.infimalConvolutionConjugate_iSup_eq_productObjective <;> assumption

#print axioms recovered_2

theorem recovered_3
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥) :
    conjugate_function (h₁ □ h₂) = conjugate_function h₁ + conjugate_function h₂ := by
  first
  | exact _root_.conjugate_function_infimal_convolution_eq_add
  | exact _root_.conjugate_function_infimal_convolution_eq_add (h₁ := h₁) (h₂ := h₂) (hh₁_ne_bot := hh₁_ne_bot) (hh₂_ne_bot := hh₂_ne_bot)
  | solve | apply _root_.conjugate_function_infimal_convolution_eq_add <;> assumption

#print axioms recovered_3

theorem recovered_4
    (h₁ h₂ : E → EReal) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₂_proper : IsProperExtendedRealFunction h₂) :
    conjugate_function (h₁ □ h₂) = conjugate_function h₁ + conjugate_function h₂ := by
  first
  | exact _root_.conjugate_function_infimal_convolution_eq_add_of_proper
  | exact _root_.conjugate_function_infimal_convolution_eq_add_of_proper (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₂_proper := hh₂_proper)
  | solve | apply _root_.conjugate_function_infimal_convolution_eq_add_of_proper <;> assumption

#print axioms recovered_4
end



end Recovery_F_1b6e1be76e2260b7cf52821f
