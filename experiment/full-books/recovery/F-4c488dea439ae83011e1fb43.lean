import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section05
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4c488dea439ae83011e1fb43



open Filter Topology

universe u v

section Chap07
section Section05

section

variable {X : Type u} [PseudoMetricSpace X]
variable {Y : Type v} [PseudoMetricSpace Y]

/-  Definition 7.5.1. A function `f : X → Y` between metric spaces is
continuous at `c` if for every `ε > 0` there is `δ > 0` such that
`dist x c < δ` implies `dist (f x) (f c) < ε`. When this holds for every
`c`, the function is continuous. -/

def recovered_0 (f : X → Y) (c : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, dist x c < δ → dist (f x) (f c) < ε

/-  The book's ε-δ continuity at a point agrees with mathlib's `ContinuousAt`. -/

example : @recovered_0 = @_root_.metricContinuousAt := rfl
#print axioms recovered_0

theorem recovered_1 (f : X → Y) (c : X) :
    metricContinuousAt (X := X) (Y := Y) f c ↔ ContinuousAt f c := by
  first
  | exact _root_.metricContinuousAt_iff_continuousAt
  | solve | apply _root_.metricContinuousAt_iff_continuousAt <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 c) →
        Tendsto (fun n => f (x n)) atTop (𝓝 (f c)) := by
  first
  | exact _root_.tendsto_nhds_iff_seq_tendsto
  | solve | apply _root_.tendsto_nhds_iff_seq_tendsto <;> assumption

#print axioms recovered_2

def recovered_3 (f : X → Y) : Prop :=
  ∀ c : X, metricContinuousAt (X := X) (Y := Y) f c

/-  The book's notion of a continuous function coincides with `Continuous`. -/

example : @recovered_3 = @_root_.metricContinuous := rfl
#print axioms recovered_3

theorem recovered_4 (f : X → Y) :
    metricContinuous (X := X) (Y := Y) f ↔ Continuous f := by
  first
  | exact _root_.metricContinuous_iff_continuous
  | solve | apply _root_.metricContinuous_iff_continuous <;> assumption

#print axioms recovered_4

theorem recovered_5 (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : Fin 2 → ℝ => MvPolynomial.eval x p) := by
  first
  | exact _root_.polynomial_two_vars_continuous
  | solve | apply _root_.polynomial_two_vars_continuous <;> assumption

#print axioms recovered_5

theorem recovered_6 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x p) := by
  first
  | exact _root_.polynomial_finite_vars_continuous
  | solve | apply _root_.polynomial_finite_vars_continuous <;> assumption

#print axioms recovered_6

theorem recovered_7 {X : Type u} [PseudoMetricSpace X]
    {f : X → ℂ} {c : X} :
    ContinuousAt f c ↔
      ContinuousAt (fun x => Complex.re (f x)) c ∧
      ContinuousAt (fun x => Complex.im (f x)) c := by
  first
  | exact _root_.continuousAt_complex_iff_real_im
  | solve | apply _root_.continuousAt_complex_iff_real_im <;> assumption

#print axioms recovered_7

lemma recovered_8 {X : Type u} [PseudoMetricSpace X]
    {Y : Type v} [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) : IsCompact (f '' K) := by
  first
  | exact _root_.compact_image_of_continuous
  | solve | apply _root_.compact_image_of_continuous <;> assumption

#print axioms recovered_8

theorem recovered_9 {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x_min x_max : X, ∀ x : X, f x_min ≤ f x ∧ f x ≤ f x_max := by
  first
  | exact _root_.continuous_on_compact_real_extrema
  | solve | apply _root_.continuous_on_compact_real_extrema <;> assumption

#print axioms recovered_9

lemma recovered_10 {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → f c ∈ U →
        ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
  first
  | exact _root_.continuousAt_iff_preimage_open_nhds
  | solve | apply _root_.continuousAt_iff_preimage_open_nhds <;> assumption

#print axioms recovered_10

theorem recovered_11 {f : X → Y} :
    Continuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (f ⁻¹' U) := by
  first
  | exact _root_.continuous_iff_preimage_open
  | solve | apply _root_.continuous_iff_preimage_open <;> assumption

#print axioms recovered_11

theorem recovered_12 {f : X → Y} (hf : Continuous f)
    {E : Set Y} (hE : IsClosed E) : IsClosed (f ⁻¹' E) := by
  first
  | exact _root_.preimage_closed_of_continuous
  | solve | apply _root_.preimage_closed_of_continuous <;> assumption

#print axioms recovered_12

theorem recovered_13 {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x : X | f x = 0} := by
  first
  | exact _root_.zero_set_closed_of_continuous
  | solve | apply _root_.zero_set_closed_of_continuous <;> assumption

#print axioms recovered_13

theorem recovered_14 {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x : X | 0 ≤ f x} := by
  first
  | exact _root_.nonneg_preimage_closed_of_continuous
  | solve | apply _root_.nonneg_preimage_closed_of_continuous <;> assumption

#print axioms recovered_14

theorem recovered_15 {f : X → ℝ} (hf : Continuous f) :
    IsOpen {x : X | 0 < f x} := by
  first
  | exact _root_.pos_preimage_open_of_continuous
  | solve | apply _root_.pos_preimage_open_of_continuous <;> assumption

#print axioms recovered_15

def recovered_16 (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → dist (f p) (f q) < ε

/-  The book's notion of uniform continuity agrees with mathlib's
`UniformContinuous`. -/

example : @recovered_16 = @_root_.metricUniformContinuous := rfl
#print axioms recovered_16

theorem recovered_17 (f : X → Y) :
    metricUniformContinuous (X := X) (Y := Y) f ↔ UniformContinuous f := by
  first
  | exact _root_.metricUniformContinuous_iff_uniformContinuous
  | solve | apply _root_.metricUniformContinuous_iff_uniformContinuous <;> assumption

#print axioms recovered_17

theorem recovered_18 [CompactSpace X] {f : X → Y}
    (hf : Continuous f) : UniformContinuous f := by
  first
  | exact _root_.continuous_uniformContinuous_of_compact
  | solve | apply _root_.continuous_uniformContinuous_of_compact <;> assumption

#print axioms recovered_18

theorem recovered_19 {a b c d : ℝ}
    (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    Continuous (fun y : Set.Icc c d => ∫ x in a..b, f x y) := by
  first
  | exact _root_.intervalIntegral_continuous_on_rectangle
  | solve | apply _root_.intervalIntegral_continuous_on_rectangle <;> assumption

#print axioms recovered_19

theorem recovered_20 {K : NNReal} {f : X → Y}
    (hf : LipschitzWith K f) : UniformContinuous f := by
  first
  | exact _root_.lipschitz_uniformContinuous
  | solve | apply _root_.lipschitz_uniformContinuous <;> assumption

#print axioms recovered_20

theorem recovered_21 :
    UniformContinuous (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  first
  | exact _root_.sqrt_uniformContinuous_on_Icc
  | solve | apply _root_.sqrt_uniformContinuous_on_Icc <;> assumption

#print axioms recovered_21

theorem recovered_22 :
    ¬ ∃ K : NNReal, LipschitzWith K (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  first
  | exact _root_.sqrt_not_Lipschitz_on_Icc
  | solve | apply _root_.sqrt_not_Lipschitz_on_Icc <;> assumption

#print axioms recovered_22

def recovered_23 (p : X) (S : Set X) : Prop :=
  ∀ ε > 0, (Metric.ball p ε ∩ (S \ {p})).Nonempty

/-  The book's notion of cluster point agrees with the topological description
as belonging to the closure of `S \ {p}`. -/

example : @recovered_23 = @_root_.metricClusterPoint := rfl
#print axioms recovered_23

theorem recovered_24 (p : X) (S : Set X) :
    metricClusterPoint (X := X) p S ↔ p ∈ closure (S \ {p}) := by
  first
  | exact _root_.metricClusterPoint_iff_mem_closure_diff
  | solve | apply _root_.metricClusterPoint_iff_mem_closure_diff <;> assumption

#print axioms recovered_24

def recovered_25 (f : X → Y) (S : Set X) (p : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ S → x ≠ p → dist x p < δ → dist (f x) L < ε

/-  The ε-δ limit within a set agrees with mathlib's `Tendsto` along the
punctured neighborhood filter. -/

example : @recovered_25 = @_root_.metricLimitWithin := rfl
#print axioms recovered_25

theorem recovered_26 (f : X → Y) (S : Set X) (p : X) (L : Y) :
    metricLimitWithin (X := X) (Y := Y) f S p L ↔
      Tendsto f (𝓝[S \ {p}] p) (𝓝 L) := by
  first
  | exact _root_.metricLimitWithin_iff_tendsto
  | solve | apply _root_.metricLimitWithin_iff_tendsto <;> assumption

#print axioms recovered_26

theorem recovered_27 {S : Set X} {p : X} {f : X → Y} {L₁ L₂ : Y}
    [T2Space Y]
    (hp : metricClusterPoint (X := X) p S)
    (h₁ : metricLimitWithin (X := X) (Y := Y) f S p L₁)
    (h₂ : metricLimitWithin (X := X) (Y := Y) f S p L₂) :
    L₁ = L₂ := by
  exact _root_.metricLimitWithin_unique (X := X) (Y := Y) hp h₁ h₂

#print axioms recovered_27

lemma recovered_28 {S : Set X} {p : X} {f : X → Y} {L : Y}
    (hp : metricClusterPoint (X := X) p S) :
    metricLimitWithin (X := X) (Y := Y) f S p L ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ S \ {p}) →
        Tendsto x atTop (𝓝 p) →
        Tendsto (fun n => f (x n)) atTop (𝓝 L) := by
  first
  | exact _root_.metricLimitWithin_iff_tendsto_seq
  | solve | apply _root_.metricLimitWithin_iff_tendsto_seq <;> assumption

#print axioms recovered_28
end

end Section05
end Chap07



end Recovery_F_4c488dea439ae83011e1fb43
