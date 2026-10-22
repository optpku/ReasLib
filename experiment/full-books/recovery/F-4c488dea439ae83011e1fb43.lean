import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section05
import ReasLib.Analysis.Complex.Continuity
import ReasLib.Analysis.Real.Sqrt
import ReasLib.Topology.Compact.RealValued
import ReasLib.Topology.Continuity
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

                                                                     
                                                                 
                                                                        
                                   

def recovered_0 (f : X → Y) (c : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, dist x c < δ → dist (f x) (f c) < ε

                                                                                 

example : @recovered_0 = (by first | exact @_root_.metricContinuousAt | (apply _root_.metricContinuousAt <;> assumption) | (intros; apply _root_.metricContinuousAt <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 (f : X → Y) (c : X) :
    metricContinuousAt (X := X) (Y := Y) f c ↔ ContinuousAt f c := by
  first
  | exact _root_.metricContinuousAt_iff_continuousAt
  | exact _root_.metricContinuousAt_iff_continuousAt (f := f) (c := c)
  | solve | apply _root_.metricContinuousAt_iff_continuousAt <;> assumption
  | solve | symm; apply _root_.metricContinuousAt_iff_continuousAt <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 c) →
        Tendsto (fun n => f (x n)) atTop (𝓝 (f c)) := by
  first
  | exact _root_.tendsto_nhds_iff_seq_tendsto
  | exact _root_.tendsto_nhds_iff_seq_tendsto (f := f) (c := c)
  | solve | apply _root_.tendsto_nhds_iff_seq_tendsto <;> assumption
  | solve | symm; apply _root_.tendsto_nhds_iff_seq_tendsto <;> assumption

#print axioms recovered_2

def recovered_3 (f : X → Y) : Prop :=
  ∀ c : X, metricContinuousAt (X := X) (Y := Y) f c

                                                                              

example : @recovered_3 = (by first | exact @_root_.metricContinuous | (apply _root_.metricContinuous <;> assumption) | (intros; apply _root_.metricContinuous <;> assumption)) := rfl
#print axioms recovered_3

theorem recovered_4 (f : X → Y) :
    metricContinuous (X := X) (Y := Y) f ↔ Continuous f := by
  first
  | exact _root_.metricContinuous_iff_continuous
  | exact _root_.metricContinuous_iff_continuous (f := f)
  | solve | apply _root_.metricContinuous_iff_continuous <;> assumption
  | solve | symm; apply _root_.metricContinuous_iff_continuous <;> assumption

#print axioms recovered_4

theorem recovered_5 (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : Fin 2 → ℝ => MvPolynomial.eval x p) := by
  first
  | exact _root_.MvPolynomial.continuous_eval
  | exact _root_.MvPolynomial.continuous_eval (p := p)
  | solve | apply _root_.MvPolynomial.continuous_eval <;> assumption
  | solve | symm; apply _root_.MvPolynomial.continuous_eval <;> assumption

#print axioms recovered_5

theorem recovered_6 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x p) := by
  first
  | exact _root_.MvPolynomial.continuous_eval
  | exact _root_.MvPolynomial.continuous_eval (n := n) (p := p)
  | solve | apply _root_.MvPolynomial.continuous_eval <;> assumption
  | solve | symm; apply _root_.MvPolynomial.continuous_eval <;> assumption

#print axioms recovered_6

theorem recovered_7 {X : Type u} [PseudoMetricSpace X]
    {f : X → ℂ} {c : X} :
    ContinuousAt f c ↔
      ContinuousAt (fun x => Complex.re (f x)) c ∧
      ContinuousAt (fun x => Complex.im (f x)) c := by
  first
  | exact _root_.Complex.continuousAt_iff_re_im
  | exact _root_.Complex.continuousAt_iff_re_im (X := X) (f := f) (c := c)
  | solve | apply _root_.Complex.continuousAt_iff_re_im <;> assumption
  | solve | symm; apply _root_.Complex.continuousAt_iff_re_im <;> assumption

#print axioms recovered_7

lemma recovered_8 {X : Type u} [PseudoMetricSpace X]
    {Y : Type v} [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) : IsCompact (f '' K) := by
  first
  | exact _root_.IsCompact.image
  | exact _root_.IsCompact.image (X := X) (Y := Y) (f := f) (hf := hf) (K := K) (hK := hK)
  | solve | apply _root_.IsCompact.image <;> assumption
  | solve | symm; apply _root_.IsCompact.image <;> assumption

#print axioms recovered_8

theorem recovered_9 {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x_min x_max : X, ∀ x : X, f x_min ≤ f x ∧ f x ≤ f x_max := by
  first
  | exact _root_.Continuous.exists_min_max
  | exact _root_.Continuous.exists_min_max (X := X) (f := f) (hf := hf)
  | solve | apply _root_.Continuous.exists_min_max <;> assumption
  | solve | symm; apply _root_.Continuous.exists_min_max <;> assumption

#print axioms recovered_9

lemma recovered_10 {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → f c ∈ U →
        ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
  first
  | exact _root_.continuousAt_iff_exists_open_subset_preimage
  | exact _root_.continuousAt_iff_exists_open_subset_preimage (f := f) (c := c)
  | solve | apply _root_.continuousAt_iff_exists_open_subset_preimage <;> assumption
  | solve | symm; apply _root_.continuousAt_iff_exists_open_subset_preimage <;> assumption

#print axioms recovered_10

theorem recovered_11 {f : X → Y} :
    Continuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (f ⁻¹' U) := by
  first
  | exact _root_.continuous_def
  | exact _root_.continuous_def (f := f)
  | solve | apply _root_.continuous_def <;> assumption
  | solve | symm; apply _root_.continuous_def <;> assumption

#print axioms recovered_11

theorem recovered_12 {f : X → Y} (hf : Continuous f)
    {E : Set Y} (hE : IsClosed E) : IsClosed (f ⁻¹' E) := by
  first
  | exact _root_.IsClosed.preimage
  | exact _root_.IsClosed.preimage (f := f) (hf := hf) (E := E) (hE := hE)
  | solve | apply _root_.IsClosed.preimage <;> assumption
  | solve | symm; apply _root_.IsClosed.preimage <;> assumption

#print axioms recovered_12

theorem recovered_13 {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x : X | f x = 0} := by
  first
  | exact _root_.zero_set_closed_of_continuous
  | exact _root_.zero_set_closed_of_continuous (f := f) (hf := hf)
  | solve | apply _root_.zero_set_closed_of_continuous <;> assumption
  | solve | symm; apply _root_.zero_set_closed_of_continuous <;> assumption

#print axioms recovered_13

theorem recovered_14 {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x : X | 0 ≤ f x} := by
  first
  | exact _root_.nonneg_preimage_closed_of_continuous
  | exact _root_.nonneg_preimage_closed_of_continuous (f := f) (hf := hf)
  | solve | apply _root_.nonneg_preimage_closed_of_continuous <;> assumption
  | solve | symm; apply _root_.nonneg_preimage_closed_of_continuous <;> assumption

#print axioms recovered_14

theorem recovered_15 {f : X → ℝ} (hf : Continuous f) :
    IsOpen {x : X | 0 < f x} := by
  first
  | exact _root_.pos_preimage_open_of_continuous
  | exact _root_.pos_preimage_open_of_continuous (f := f) (hf := hf)
  | solve | apply _root_.pos_preimage_open_of_continuous <;> assumption
  | solve | symm; apply _root_.pos_preimage_open_of_continuous <;> assumption

#print axioms recovered_15

def recovered_16 (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → dist (f p) (f q) < ε

                                                                 
                       

example : @recovered_16 = (by first | exact @_root_.metricUniformContinuous | (apply _root_.metricUniformContinuous <;> assumption) | (intros; apply _root_.metricUniformContinuous <;> assumption)) := rfl
#print axioms recovered_16

theorem recovered_17 (f : X → Y) :
    metricUniformContinuous (X := X) (Y := Y) f ↔ UniformContinuous f := by
  first
  | exact _root_.metricUniformContinuous_iff_uniformContinuous
  | exact _root_.metricUniformContinuous_iff_uniformContinuous (f := f)
  | solve | apply _root_.metricUniformContinuous_iff_uniformContinuous <;> assumption
  | solve | symm; apply _root_.metricUniformContinuous_iff_uniformContinuous <;> assumption

#print axioms recovered_17

theorem recovered_18 [CompactSpace X] {f : X → Y}
    (hf : Continuous f) : UniformContinuous f := by
  first
  | exact _root_.CompactSpace.uniformContinuous_of_continuous
  | exact _root_.CompactSpace.uniformContinuous_of_continuous (f := f) (hf := hf)
  | solve | apply _root_.CompactSpace.uniformContinuous_of_continuous <;> assumption
  | solve | symm; apply _root_.CompactSpace.uniformContinuous_of_continuous <;> assumption

#print axioms recovered_18

theorem recovered_19 {a b c d : ℝ}
    (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    Continuous (fun y : Set.Icc c d => ∫ x in a..b, f x y) := by
  first
  | exact _root_.intervalIntegral_continuous_on_rectangle
  | exact _root_.intervalIntegral_continuous_on_rectangle (a := a) (b := b) (c := c) (d := d) (f := f) (hf := hf)
  | solve | apply _root_.intervalIntegral_continuous_on_rectangle <;> assumption
  | solve | symm; apply _root_.intervalIntegral_continuous_on_rectangle <;> assumption

#print axioms recovered_19

theorem recovered_20 {K : NNReal} {f : X → Y}
    (hf : LipschitzWith K f) : UniformContinuous f := by
  first
  | exact _root_.LipschitzWith.uniformContinuous
  | exact _root_.LipschitzWith.uniformContinuous (K := K) (f := f) (hf := hf)
  | solve | apply _root_.LipschitzWith.uniformContinuous <;> assumption
  | solve | symm; apply _root_.LipschitzWith.uniformContinuous <;> assumption

#print axioms recovered_20

theorem recovered_21 :
    UniformContinuous (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  first
  | exact _root_.Real.uniformContinuous_sqrt_Icc
  | solve | apply _root_.Real.uniformContinuous_sqrt_Icc <;> assumption
  | solve | symm; apply _root_.Real.uniformContinuous_sqrt_Icc <;> assumption

#print axioms recovered_21

theorem recovered_22 :
    ¬ ∃ K : NNReal, LipschitzWith K (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  first
  | exact _root_.Real.not_lipschitzWith_sqrt_Icc
  | solve | apply _root_.Real.not_lipschitzWith_sqrt_Icc <;> assumption
  | solve | symm; apply _root_.Real.not_lipschitzWith_sqrt_Icc <;> assumption

#print axioms recovered_22

def recovered_23 (p : X) (S : Set X) : Prop :=
  ∀ ε > 0, (Metric.ball p ε ∩ (S \ {p})).Nonempty

                                                                              
                                            

example : @recovered_23 = (by first | exact @_root_.metricClusterPoint | (apply _root_.metricClusterPoint <;> assumption) | (intros; apply _root_.metricClusterPoint <;> assumption)) := rfl
#print axioms recovered_23

theorem recovered_24 (p : X) (S : Set X) :
    metricClusterPoint (X := X) p S ↔ p ∈ closure (S \ {p}) := by
  first
  | exact _root_.metricClusterPoint_iff_mem_closure_diff
  | exact _root_.metricClusterPoint_iff_mem_closure_diff (p := p) (S := S)
  | solve | apply _root_.metricClusterPoint_iff_mem_closure_diff <;> assumption
  | solve | symm; apply _root_.metricClusterPoint_iff_mem_closure_diff <;> assumption

#print axioms recovered_24

def recovered_25 (f : X → Y) (S : Set X) (p : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ S → x ≠ p → dist x p < δ → dist (f x) L < ε

                                                                        
                                 

example : @recovered_25 = (by first | exact @_root_.metricLimitWithin | (apply _root_.metricLimitWithin <;> assumption) | (intros; apply _root_.metricLimitWithin <;> assumption)) := rfl
#print axioms recovered_25

theorem recovered_26 (f : X → Y) (S : Set X) (p : X) (L : Y) :
    metricLimitWithin (X := X) (Y := Y) f S p L ↔
      Tendsto f (𝓝[S \ {p}] p) (𝓝 L) := by
  first
  | exact _root_.metricLimitWithin_iff_tendsto
  | exact _root_.metricLimitWithin_iff_tendsto (f := f) (S := S) (p := p) (L := L)
  | solve | apply _root_.metricLimitWithin_iff_tendsto <;> assumption
  | solve | symm; apply _root_.metricLimitWithin_iff_tendsto <;> assumption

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
  | exact _root_.metricLimitWithin_iff_tendsto_seq (S := S) (p := p) (f := f) (L := L) (hp := hp)
  | solve | apply _root_.metricLimitWithin_iff_tendsto_seq <;> assumption
  | solve | symm; apply _root_.metricLimitWithin_iff_tendsto_seq <;> assumption

#print axioms recovered_28
end

end Section05
end Chap07



end Recovery_F_4c488dea439ae83011e1fb43
