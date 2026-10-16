import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1c573435d3890a006eedccea







open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02
set_option maxHeartbeats 800000 in
-- Needed for the long Darboux-sum argument to elaborate without timeouts.
/-  Proposition 5.2.4 (Linearity): Let `f` and `g` be Riemann integrable on the
closed interval `[a, b]` and let `α : ℝ`.
* (i) The scalar multiple `α • f` belongs to `ℛ([a, b])` and
  `∫_a^b α • f = α * ∫_a^b f`.
* (ii) The sum `f + g` belongs to `ℛ([a, b])` and
  `∫_a^b (f + g) = ∫_a^b f + ∫_a^b g`. -/

lemma recovered_0 {a b α : ℝ} {f g : ℝ → ℝ}
    (hf : RiemannIntegrableOn f a b) (hg : RiemannIntegrableOn g a b) :
    (∃ hαf : RiemannIntegrableOn (fun x => α * f x) a b,
        riemannIntegral (fun x => α * f x) a b hαf =
          α * riemannIntegral f a b hf) ∧
      ∃ hfg : RiemannIntegrableOn (fun x => f x + g x) a b,
        riemannIntegral (fun x => f x + g x) a b hfg =
          riemannIntegral f a b hf + riemannIntegral g a b hg := by
  first
  | exact _root_.riemannIntegral_linearity
  | solve | apply _root_.riemannIntegral_linearity <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b : ℝ} {f g : ℝ → ℝ}
    (hbound_f : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hbound_g : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M) :
    upperDarbouxIntegral (fun x => f x + g x) a b ≤
        upperDarbouxIntegral f a b + upperDarbouxIntegral g a b ∧
      lowerDarbouxIntegral (fun x => f x + g x) a b ≥
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral g a b := by
  first
  | exact _root_.darbouxIntegral_add_le_add
  | solve | apply _root_.darbouxIntegral_add_le_add <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b : ℝ} {f g : ℝ → ℝ}
    (hbound_f : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hbound_g : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M)
    (hmono : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b ∧
      upperDarbouxIntegral f a b ≤ upperDarbouxIntegral g a b := by
  first
  | exact _root_.darbouxIntegral_monotone
  | solve | apply _root_.darbouxIntegral_monotone <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b : ℝ} {f g : ℝ → ℝ}
    (hmono : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hf : RiemannIntegrableOn f a b) (hg : RiemannIntegrableOn g a b) :
    riemannIntegral f a b hf ≤ riemannIntegral g a b hg := by
  first
  | exact _root_.riemannIntegral_monotone
  | solve | apply _root_.riemannIntegral_monotone <;> assumption

#print axioms recovered_3
end Section02
end Chap05



end Recovery_F_1c573435d3890a006eedccea
