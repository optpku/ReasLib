import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section04
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9cfd5bee6c41fdd049762953



open Filter Topology

section Chap03
section Section04

/-  Definition 3.4.1. A function `f : S → ℝ` is uniformly continuous if for every `ε > 0`
there exists `δ > 0` such that whenever `x, c ∈ S` with `|x - c| < δ`, then
`|f x - f c| < ε`. -/

def recovered_0 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x c : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

/-  The book definition of uniform continuity on a subset of `ℝ` is equivalent to the standard
`UniformContinuous` predicate for functions on the subtype. -/

example : @recovered_0 = @_root_.book_uniformContinuous := rfl
#print axioms recovered_0

lemma recovered_1 {S : Set ℝ} {f : S → ℝ} :
    book_uniformContinuous S f ↔ UniformContinuous f := by
  first
  | exact _root_.book_uniformContinuous_iff_uniformContinuous
  | solve | apply _root_.book_uniformContinuous_iff_uniformContinuous <;> assumption

#print axioms recovered_1

lemma recovered_2
    {x y : {t // t ∈ Set.Icc (0 : ℝ) 1}} :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| ≤ 2 * |(x : ℝ) - (y : ℝ)| := by
  first
  | exact _root_.abs_sq_sub_sq_le_two_abs_sub
  | solve | apply _root_.abs_sq_sub_sq_le_two_abs_sub <;> assumption

#print axioms recovered_2

lemma recovered_3 :
    UniformContinuous (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ) ^ 2) := by
  first
  | exact _root_.uniformContinuous_sq_on_Icc
  | solve | apply _root_.uniformContinuous_sq_on_Icc <;> assumption

#print axioms recovered_3

lemma recovered_4 : ¬ UniformContinuous (fun x : ℝ => x ^ 2) := by
  first
  | exact _root_.not_uniformContinuous_sq
  | solve | apply _root_.not_uniformContinuous_sq <;> assumption

#print axioms recovered_4

lemma recovered_5 {δ : ℝ} (hδ : 0 < δ) :
    min (δ / 2) (1 / 3) ∈ Set.Ioo (0 : ℝ) 1 := by
  first
  | exact _root_.min_half_delta_mem_Ioo
  | solve | apply _root_.min_half_delta_mem_Ioo <;> assumption

#print axioms recovered_5

lemma recovered_6 {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 3) :
    |t⁻¹ - (2 * t)⁻¹| ≥ (3 : ℝ) / 2 := by
  first
  | exact _root_.inv_gap_for_double
  | solve | apply _root_.inv_gap_for_double <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    ¬ UniformContinuous (fun x : {x // x ∈ Set.Ioo (0 : ℝ) 1} => (x : ℝ)⁻¹) := by
  first
  | exact _root_.not_uniformContinuous_inv_on_Ioo
  | solve | apply _root_.not_uniformContinuous_inv_on_Ioo <;> assumption

#print axioms recovered_7

lemma recovered_8 {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : UniformContinuousOn f (Set.Icc a b) := by
  first
  | exact _root_.uniformContinuousOn_Icc_of_continuous
  | solve | apply _root_.uniformContinuousOn_Icc_of_continuous <;> assumption

#print axioms recovered_8

lemma uniformContinuous.recovered_9 {S : Set ℝ} {f : S → ℝ} (hf : UniformContinuous f)
    {x : ℕ → S} (hx : CauchySeq x) : CauchySeq fun n => f (x n) := by
  first
  | exact _root_.uniformContinuous.cauchySeq_image
  | solve | apply _root_.uniformContinuous.cauchySeq_image <;> assumption

#print axioms uniformContinuous.recovered_9

lemma uniformContinuousOn.recovered_10 {S : Set ℝ} {f : ℝ → ℝ}
    (hf : UniformContinuousOn f S) {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ S) (hxC : CauchySeq x) :
    CauchySeq fun n => f (x n) := by
  first
  | exact _root_.uniformContinuousOn.cauchySeq_image
  | solve | apply _root_.uniformContinuousOn.cauchySeq_image <;> assumption

#print axioms uniformContinuousOn.recovered_10

lemma recovered_11 {x : ℕ → ℝ} {l : ℝ}
    (hx : Tendsto x atTop (nhds l)) : CauchySeq x := by
  first
  | exact _root_.cauchySeq_of_tendsto
  | solve | apply _root_.cauchySeq_of_tendsto <;> assumption

#print axioms recovered_11

private lemma recovered_12 {a b : ℝ} :
    Set.Ioo a b ⊆ Set.Icc a b := by
  first
  | exact _root_.inclusion_Ioo_Icc_subset
  | solve | apply _root_.inclusion_Ioo_Icc_subset <;> assumption

#print axioms recovered_12

lemma recovered_13 {a b : ℝ} (h : a < b) :
    IsDenseInducing
      (Set.inclusion (inclusion_Ioo_Icc_subset : Set.Ioo a b ⊆ Set.Icc a b)) := by
  first
  | exact _root_.denseInducing_subtype_Ioo_Icc
  | solve | apply _root_.denseInducing_subtype_Ioo_Icc <;> assumption

#print axioms recovered_13

lemma recovered_14 {a b : ℝ} :
    IsUniformInducing
      (Set.inclusion (inclusion_Ioo_Icc_subset : Set.Ioo a b ⊆ Set.Icc a b)) := by
  first
  | exact _root_.uniformInducing_subtype_Ioo_Icc
  | solve | apply _root_.uniformInducing_subtype_Ioo_Icc <;> assumption

#print axioms recovered_14

lemma recovered_15 {a b : ℝ} {f : ℝ → ℝ}
    (h : a < b) (hf : UniformContinuousOn f (Set.Ioo a b)) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc a b) ∧
      Set.EqOn g f (Set.Ioo a b) ∧
      Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds (g a)) ∧
      Tendsto f (nhdsWithin b (Set.Iio b)) (nhds (g b)) := by
  first
  | exact _root_.uniformContinuousOn_extend_to_Icc
  | solve | apply _root_.uniformContinuousOn_extend_to_Icc <;> assumption

#print axioms recovered_15

lemma recovered_16 {a b : ℝ} (h : a < b) (f : ℝ → ℝ) :
    UniformContinuousOn f (Set.Ioo a b) ↔
      ∃ L_a L_b : ℝ,
        Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds L_a) ∧
        Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds L_b) ∧
        ∃ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc a b) ∧
          (∀ x ∈ Set.Ioo a b, g x = f x) ∧
          g a = L_a ∧ g b = L_b := by
  first
  | exact _root_.uniformContinuousOn_Ioo_iff_limits_extend
  | solve | apply _root_.uniformContinuousOn_Ioo_iff_limits_extend <;> assumption

#print axioms recovered_16

def recovered_17 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : S, |f x - f y| ≤ K * |(x : ℝ) - (y : ℝ)|

/-  The book definition of Lipschitz continuity on a subset of `ℝ` coincides with the
existence of some `ℝ≥0` Lipschitz constant for the subtype. -/

example : @recovered_17 = @_root_.book_lipschitzOn := rfl
#print axioms recovered_17

lemma recovered_18 {S : Set ℝ} {f : S → ℝ} :
    book_lipschitzOn S f ↔ ∃ K : NNReal, LipschitzWith K f := by
  first
  | exact _root_.book_lipschitzOn_iff_lipschitzWith
  | solve | apply _root_.book_lipschitzOn_iff_lipschitzWith <;> assumption

#print axioms recovered_18

lemma recovered_19 {S : Set ℝ} {f : S → ℝ}
    (hf : book_lipschitzOn S f) : UniformContinuous f := by
  first
  | exact _root_.uniformContinuous_of_book_lipschitzOn
  | solve | apply _root_.uniformContinuous_of_book_lipschitzOn <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    LipschitzWith (1 : NNReal) fun x : ℝ => Real.sin x := by
  first
  | exact _root_.lipschitzWith_one_real_sin
  | solve | apply _root_.lipschitzWith_one_real_sin <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    LipschitzWith (1 : NNReal) fun x : ℝ => Real.cos x := by
  first
  | exact _root_.lipschitzWith_one_real_cos
  | solve | apply _root_.lipschitzWith_one_real_cos <;> assumption

#print axioms recovered_21

lemma recovered_22 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
  first
  | exact _root_.sqrt_sub_le_sqrt_sub
  | solve | apply _root_.sqrt_sub_le_sqrt_sub <;> assumption

#print axioms recovered_22

lemma recovered_23 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  first
  | exact _root_.abs_sqrt_sub_le_sqrt_abs
  | solve | apply _root_.abs_sqrt_sub_le_sqrt_abs <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    book_lipschitzOn (Set.Ici (1 : ℝ)) (fun x : Set.Ici (1 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.book_lipschitzOn_sqrt_Ici_one
  | solve | apply _root_.book_lipschitzOn_sqrt_Ici_one <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    ¬ book_lipschitzOn (Set.Ici (0 : ℝ)) (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.not_book_lipschitzOn_sqrt_Ici_zero
  | solve | apply _root_.not_book_lipschitzOn_sqrt_Ici_zero <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    UniformContinuous (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.uniformContinuous_sqrt_Ici_zero
  | solve | apply _root_.uniformContinuous_sqrt_Ici_zero <;> assumption

#print axioms recovered_26
end Section04
end Chap03



end Recovery_F_9cfd5bee6c41fdd049762953
