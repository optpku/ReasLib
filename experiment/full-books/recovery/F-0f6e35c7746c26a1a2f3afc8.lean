import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0f6e35c7746c26a1a2f3afc8







open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02
/-  Lemma 5.2.1: If `a < b < c` and `f : [a, c] → ℝ` is bounded, then the
lower and upper Darboux integrals over `[a, c]` split as the sums of the
integrals over `[a, b]` and `[b, c]`. That is,
`∫̲_a^c f = ∫̲_a^b f + ∫̲_b^c f` and `∫̅_a^c f = ∫̅_a^b f + ∫̅_b^c f`. -/

lemma recovered_0 {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c)
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M) :
    lowerDarbouxIntegral f a c =
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c ∧
      upperDarbouxIntegral f a c =
        upperDarbouxIntegral f a b + upperDarbouxIntegral f b c := by
  first
  | exact _root_.darbouxIntegral_add
  | solve | apply _root_.darbouxIntegral_add <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c) :
    RiemannIntegrableOn f a c ↔
      RiemannIntegrableOn f a b ∧ RiemannIntegrableOn f b c := by
  first
  | exact _root_.riemannIntegrableOn_interval_split
  | solve | apply _root_.riemannIntegrableOn_interval_split <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (hf : RiemannIntegrableOn f a c) :
    ∃ hf_ab : RiemannIntegrableOn f a b,
      ∃ hf_bc : RiemannIntegrableOn f b c,
        riemannIntegral f a c hf =
          riemannIntegral f a b hf_ab + riemannIntegral f b c hf_bc := by
  first
  | exact _root_.riemannIntegral_split
  | solve | apply _root_.riemannIntegral_split <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : RiemannIntegrableOn f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    RiemannIntegrableOn f c d := by
  first
  | exact _root_.riemannIntegrableOn_subinterval
  | solve | apply _root_.riemannIntegrableOn_subinterval <;> assumption

#print axioms recovered_3
end Section02
end Chap05



end Recovery_F_0f6e35c7746c26a1a2f3afc8
