import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5bac2767d433521405d41f54







-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Helper for Theorem 2.8: a real-valued convex function stays convex after coercion to `EReal`.
-/

lemma recovered_0 {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) :
    is_convex_function (Real.toEReal ∘ ω) := by
  first
  | exact _root_.toERealIsConvexFunction
  | exact _root_.toERealIsConvexFunction (ω := ω) (hω := hω)
  | solve | apply _root_.toERealIsConvexFunction <;> assumption

#print axioms recovered_0

lemma recovered_1 {f : E × E → EReal} [Nonempty E] {x : E} {a : EReal}
    (h : sInf (Set.range (fun y : E ↦ f (x, y))) < a) :
    ∃ y : E, f (x, y) < a := by
  first
  | exact _root_.existsFiberLtOfSInfRangeLt
  | exact _root_.existsFiberLtOfSInfRangeLt (f := f) (x := x) (a := a) (h := h)
  | solve | apply _root_.existsFiberLtOfSInfRangeLt <;> assumption

#print axioms recovered_1

lemma recovered_2 {z : EReal} {r : ℝ}
    (h : ∀ ε > 0, z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  first
  | exact _root_.erealLeCoeOfForallPosAdd
  | exact _root_.erealLeCoeOfForallPosAdd (z := z) (r := r) (h := h)
  | solve | apply _root_.erealLeCoeOfForallPosAdd <;> assumption

#print axioms recovered_2

lemma recovered_3 {f : E × E → EReal} [Nonempty E]
    (hf : is_convex_function f) {x₁ x₂ : E} {r₁ r₂ a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε)
    (hx₁ : sInf (Set.range (fun y : E ↦ f (x₁, y))) ≤ (r₁ : EReal))
    (hx₂ : sInf (Set.range (fun y : E ↦ f (x₂, y))) ≤ (r₂ : EReal)) :
    sInf (Set.range (fun y : E ↦ f (a • x₁ + b • x₂, y)))
      ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
  first
  | exact _root_.partialInfimumOnSecondComboLeAddEps
  | exact _root_.partialInfimumOnSecondComboLeAddEps (f := f) (hf := hf) (x₁ := x₁) (x₂ := x₂) (r₁ := r₁) (r₂ := r₂) (a := a) (b := b) (ε := ε) (ha := ha) (hb := hb) (hab := hab) (hε := hε) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.partialInfimumOnSecondComboLeAddEps <;> assumption

#print axioms recovered_3

lemma recovered_4 {f : E × E → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ sInf (Set.range (fun y : E ↦ f (x, y)))) := by
  first
  | exact _root_.partialInfimumOnSecondIsConvex
  | exact _root_.partialInfimumOnSecondIsConvex (f := f) (hf := hf)
  | solve | apply _root_.partialInfimumOnSecondIsConvex <;> assumption

#print axioms recovered_4

lemma recovered_5 {f : E × E → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ ⨅ y : E, f (x, y)) := by
  first
  | exact _root_.partialIInfOnSecondIsConvex
  | exact _root_.partialIInfOnSecondIsConvex (f := f) (hf := hf)
  | solve | apply _root_.partialIInfOnSecondIsConvex <;> assumption

#print axioms recovered_5

lemma recovered_6 (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂)
    (h₁_ne_bot : ∀ x, h₁ x ≠ ⊥) :
    is_convex_function (fun p : E × E ↦ h₁ p.2 + (Real.toEReal ∘ h₂) (p.1 - p.2)) := by
  first
  | exact _root_.infimalConvolutionKernelConvex
  | exact _root_.infimalConvolutionKernelConvex (h₁ := h₁) (h₂ := h₂) (hh₁_convex := hh₁_convex) (hh₂ := hh₂) (h₁_ne_bot := h₁_ne_bot)
  | solve | apply _root_.infimalConvolutionKernelConvex <;> assumption

#print axioms recovered_6

lemma recovered_7 (h₁ : E → EReal) (h₂ : E → ℝ)
    (u : E) (hu : h₁ u = ⊥) (x : E) :
    (h₁ □ (Real.toEReal ∘ h₂)) x = ⊥ := by
  first
  | exact _root_.infimalConvolution_eq_bot_of_exists_eq_bot
  | exact _root_.infimalConvolution_eq_bot_of_exists_eq_bot (h₁ := h₁) (h₂ := h₂) (u := u) (hu := hu) (x := x)
  | solve | apply _root_.infimalConvolution_eq_bot_of_exists_eq_bot <;> assumption

#print axioms recovered_7

lemma recovered_8 (h₁ : E → EReal)
    (h_empty : ¬ (effective_domain h₁).Nonempty) :
    ∀ x, h₁ x = ⊤ := by
  first
  | exact _root_.forall_eq_top_of_not_effectiveDomain_nonempty
  | exact _root_.forall_eq_top_of_not_effectiveDomain_nonempty (h₁ := h₁) (h_empty := h_empty)
  | solve | apply _root_.forall_eq_top_of_not_effectiveDomain_nonempty <;> assumption

#print axioms recovered_8

theorem recovered_9 (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)) := by
  first
  | exact _root_.infimal_convolution_is_convex_of_proper
  | exact _root_.infimal_convolution_is_convex_of_proper (h₁ := h₁) (h₂ := h₂) (hh₁_proper := hh₁_proper) (hh₁_convex := hh₁_convex) (hh₂ := hh₂)
  | solve | apply _root_.infimal_convolution_is_convex_of_proper <;> assumption

#print axioms recovered_9

theorem recovered_10 (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁) (hh₂ : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (h₁ □ (Real.toEReal ∘ h₂)) := by
  first
  | exact _root_.infimal_convolution_is_convex
  | exact _root_.infimal_convolution_is_convex (h₁ := h₁) (h₂ := h₂) (hh₁_convex := hh₁_convex) (hh₂ := hh₂)
  | solve | apply _root_.infimal_convolution_is_convex <;> assumption

#print axioms recovered_10
end

end



end Recovery_F_5bac2767d433521405d41f54
