import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section06
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_85b7f6be3730bde82e74b4ab



universe u v

section Chap07
section Section06

section

variable {X : Type u} [PseudoMetricSpace X]
variable {Y : Type v} [PseudoMetricSpace Y]

/-  Definition 7.6.1. A map `φ : X → Y` between metric spaces is a contraction
if it is `k`-Lipschitz for some `k < 1`, i.e., there exists `k < 1` such that
`dist (φ p) (φ q) ≤ k * dist p q` for all `p, q`. For a self-map `φ : X → X`,
a point `x` is a fixed point when `φ x = x`. -/

def recovered_0 (φ : X → Y) : Prop :=
  ∃ k : NNReal, (k : ℝ) < 1 ∧ LipschitzWith k φ


example : @recovered_0 = @_root_.contraction := rfl
#print axioms recovered_0

def recovered_1 (φ : X → X) (x : X) : Prop :=
  φ x = x


example : @recovered_1 = @_root_.fixedPoint := rfl
#print axioms recovered_1
omit [PseudoMetricSpace X]

/-  The book's fixed point notion coincides with `Function.IsFixedPt`. -/

theorem recovered_2 (φ : X → X) (x : X) :
    fixedPoint (X := X) φ x ↔ Function.IsFixedPt φ x := by
  first
  | exact _root_.fixedPoint_iff_isFixedPt
  | solve | apply _root_.fixedPoint_iff_isFixedPt <;> assumption

#print axioms recovered_2
end

/-  Theorem 7.6.2 (contraction mapping principle or Banach fixed point theorem).
If `(X, d)` is a nonempty complete metric space and `φ : X → X` is a contraction,
then `φ` has a unique fixed point. -/

theorem recovered_3
    (X : Type u) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (φ : X → X) (hφ : contraction (X := X) (Y := X) φ) :
    ∃! x : X, fixedPoint (X := X) φ x := by
  first
  | exact _root_.contraction_unique_fixedPoint
  | solve | apply _root_.contraction_unique_fixedPoint <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a b c d x₀ y₀ L : ℝ}
    (hI : a ≤ b) (hJ : c ≤ d)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hy₀ : y₀ ∈ Set.Ioo c d)
    (F : ℝ → ℝ → ℝ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc a b ×ˢ Set.Icc c d))
    (hL_nonneg : 0 ≤ L)
    (hF_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ z ∈ Set.Icc c d,
      |F x y - F x z| ≤ L * |y - z|) :
    ∃ h > 0,
      Set.Icc (x₀ - h) (x₀ + h) ⊆ Set.Icc a b ∧
      ∃ f : ℝ → ℝ,
        DifferentiableOn ℝ f (Set.Icc (x₀ - h) (x₀ + h)) ∧
          (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), f x ∈ Set.Icc c d) ∧
          f x₀ = y₀ ∧
          (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), HasDerivAt f (F x (f x)) x) ∧
          ∀ g : ℝ → ℝ,
            DifferentiableOn ℝ g (Set.Icc (x₀ - h) (x₀ + h)) →
            (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), g x ∈ Set.Icc c d) →
            g x₀ = y₀ →
            (∀ x ∈ Set.Icc (x₀ - h) (x₀ + h), HasDerivAt g (F x (g x)) x) →
            Set.EqOn g f (Set.Icc (x₀ - h) (x₀ + h)) := by
  first
  | exact _root_.metric_picard_existence_uniqueness
  | solve | apply _root_.metric_picard_existence_uniqueness <;> assumption

#print axioms recovered_4
end Section06
end Chap07



end Recovery_F_85b7f6be3730bde82e74b4ab
