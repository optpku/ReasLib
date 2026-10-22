import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section04
import ReasLib.Analysis.Real.Sqrt
import ReasLib.Analysis.Real.UniformContinuity
import ReasLib.Topology.Order.Interval
import ReasLib.Topology.UniformSpace.Cauchy
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9cfd5bee6c41fdd049762953



open Filter Topology

section Chap03
section Section04

                                                                                         
                                                                           
                     

def recovered_0 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x c : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

                                                                                              
                                                              

example : @recovered_0 = (by first | exact @_root_.book_uniformContinuous | (apply _root_.book_uniformContinuous <;> assumption) | (intros; apply _root_.book_uniformContinuous <;> assumption)) := rfl
#print axioms recovered_0
abbrev book_uniformContinuous (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x c : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

                                                                                              
                                                              

lemma recovered_1 {S : Set ℝ} {f : S → ℝ} :
    book_uniformContinuous S f ↔ UniformContinuous f := by
  first
  | exact _root_.book_uniformContinuous_iff_uniformContinuous
  | exact _root_.book_uniformContinuous_iff_uniformContinuous (S := S) (f := f)
  | solve | apply _root_.book_uniformContinuous_iff_uniformContinuous <;> assumption
  | solve | symm; apply _root_.book_uniformContinuous_iff_uniformContinuous <;> assumption

#print axioms recovered_1
alias «book_uniformContinuous_iff_uniformContinuous» := recovered_1

lemma recovered_2
    {x y : {t // t ∈ Set.Icc (0 : ℝ) 1}} :
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| ≤ 2 * |(x : ℝ) - (y : ℝ)| := by
  first
  | exact _root_.Real.abs_sq_sub_sq_le_two_abs_sub
  | exact _root_.Real.abs_sq_sub_sq_le_two_abs_sub (x := x) (y := y)
  | solve | apply _root_.Real.abs_sq_sub_sq_le_two_abs_sub <;> assumption
  | solve | symm; apply _root_.Real.abs_sq_sub_sq_le_two_abs_sub <;> assumption

#print axioms recovered_2
alias «abs_sq_sub_sq_le_two_abs_sub» := recovered_2

lemma recovered_3 :
    UniformContinuous (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ) ^ 2) := by
  first
  | exact _root_.Real.uniformContinuous_sq_on_Icc
  | solve | apply _root_.Real.uniformContinuous_sq_on_Icc <;> assumption
  | solve | symm; apply _root_.Real.uniformContinuous_sq_on_Icc <;> assumption

#print axioms recovered_3
alias «uniformContinuous_sq_on_Icc» := recovered_3

lemma recovered_4 : ¬ UniformContinuous (fun x : ℝ => x ^ 2) := by
  first
  | exact _root_.Real.not_uniformContinuous_sq
  | solve | apply _root_.Real.not_uniformContinuous_sq <;> assumption
  | solve | symm; apply _root_.Real.not_uniformContinuous_sq <;> assumption

#print axioms recovered_4
alias «not_uniformContinuous_sq» := recovered_4

lemma recovered_5 {δ : ℝ} (hδ : 0 < δ) :
    min (δ / 2) (1 / 3) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hhalf : 0 < δ / 2 := half_pos hδ
    have hthird : 0 < (1 : ℝ) / 3 := by norm_num
    exact lt_min hhalf hthird
  · have hthird_lt_one : (1 / 3 : ℝ) < 1 := by norm_num
    exact lt_of_le_of_lt (min_le_right _ _) hthird_lt_one

#print axioms recovered_5
alias «min_half_delta_mem_Ioo» := recovered_5

lemma recovered_6 {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 3) :
    |t⁻¹ - (2 * t)⁻¹| ≥ (3 : ℝ) / 2 := by
  have h2t_pos : 0 < 2 * t := mul_pos (by norm_num) ht
  have hdiff : |t⁻¹ - (2 * t)⁻¹| = 1 / (2 * t) := by
    have hpos : 0 < 1 / (2 * t) := one_div_pos.mpr h2t_pos
    have hneg : t⁻¹ - (2 * t)⁻¹ = 1 / (2 * t) := by
      have htne : t ≠ 0 := ne_of_gt ht
      have htwo : (2 : ℝ) ≠ 0 := by norm_num
      have hcalc : t⁻¹ - (2 * t)⁻¹ = ((2 : ℝ) - 1) / (2 * t) := by
        field_simp [htne, htwo]
      have : ((2 : ℝ) - 1) = 1 := by norm_num
      simpa [this] using hcalc
    have hpos' : 0 < t⁻¹ - (2 * t)⁻¹ := hneg.symm ▸ hpos
    have habs : |t⁻¹ - (2 * t)⁻¹| = t⁻¹ - (2 * t)⁻¹ := abs_of_pos hpos'
    calc
      |t⁻¹ - (2 * t)⁻¹| = t⁻¹ - (2 * t)⁻¹ := habs
      _ = 1 / (2 * t) := hneg
  have htwo_nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  have h2t_le : 2 * t ≤ 2 / 3 := by
    have := mul_le_mul_of_nonneg_left hle htwo_nonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hbound :
      (3 : ℝ) / 2 ≤ 1 / (2 * t) := by
    have haux : 1 / (2 / 3 : ℝ) ≤ 1 / (2 * t) :=
      one_div_le_one_div_of_le h2t_pos h2t_le
    have : 1 / (2 / 3 : ℝ) = (3 : ℝ) / 2 := by norm_num
    simpa [this] using haux
  exact hdiff.symm ▸ hbound

#print axioms recovered_6
alias «inv_gap_for_double» := recovered_6

lemma recovered_7 :
    ¬ UniformContinuous (fun x : {x // x ∈ Set.Ioo (0 : ℝ) 1} => (x : ℝ)⁻¹) := by
  first
  | exact _root_.Real.not_uniformContinuous_inv_on_Ioo
  | solve | apply _root_.Real.not_uniformContinuous_inv_on_Ioo <;> assumption
  | solve | symm; apply _root_.Real.not_uniformContinuous_inv_on_Ioo <;> assumption

#print axioms recovered_7
alias «not_uniformContinuous_inv_on_Ioo» := recovered_7

lemma recovered_8 {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : UniformContinuousOn f (Set.Icc a b) := by
  simpa using (isCompact_Icc.uniformContinuousOn_of_continuous hf)
#print axioms recovered_8
alias «uniformContinuousOn_Icc_of_continuous» := recovered_8

lemma uniformContinuous.recovered_9 {S : Set ℝ} {f : S → ℝ} (hf : UniformContinuous f)
    {x : ℕ → S} (hx : CauchySeq x) : CauchySeq fun n => f (x n) := by
  first
  | exact _root_.UniformContinuous.comp_cauchySeq
  | exact _root_.UniformContinuous.comp_cauchySeq (S := S) (f := f) (hf := hf) (x := x) (hx := hx)
  | solve | apply _root_.UniformContinuous.comp_cauchySeq <;> assumption
  | solve | symm; apply _root_.UniformContinuous.comp_cauchySeq <;> assumption

#print axioms uniformContinuous.recovered_9
alias «uniformContinuous».«cauchySeq_image» := uniformContinuous.recovered_9

lemma uniformContinuousOn.recovered_10 {S : Set ℝ} {f : ℝ → ℝ}
    (hf : UniformContinuousOn f S) {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ S) (hxC : CauchySeq x) :
    CauchySeq fun n => f (x n) := by
  first
  | exact _root_.UniformContinuousOn.comp_cauchySeq
  | exact _root_.UniformContinuousOn.comp_cauchySeq (S := S) (f := f) (hf := hf) (x := x) (hx := hx) (hxC := hxC)
  | solve | apply _root_.UniformContinuousOn.comp_cauchySeq <;> assumption
  | solve | symm; apply _root_.UniformContinuousOn.comp_cauchySeq <;> assumption

#print axioms uniformContinuousOn.recovered_10
alias «uniformContinuousOn».«cauchySeq_image» := uniformContinuousOn.recovered_10

lemma recovered_11 {x : ℕ → ℝ} {l : ℝ}
    (hx : Tendsto x atTop (nhds l)) : CauchySeq x := by
  first
  | exact _root_.Filter.Tendsto.cauchySeq
  | exact _root_.Filter.Tendsto.cauchySeq (x := x) (l := l) (hx := hx)
  | solve | apply _root_.Filter.Tendsto.cauchySeq <;> assumption
  | solve | symm; apply _root_.Filter.Tendsto.cauchySeq <;> assumption

#print axioms recovered_11
alias «cauchySeq_of_tendsto» := recovered_11

private lemma recovered_12 {a b : ℝ} :
    Set.Ioo a b ⊆ Set.Icc a b := by
  first
  | exact _root_.Set.Ioo_subset_Icc_self
  | exact _root_.Set.Ioo_subset_Icc_self (a := a) (b := b)
  | solve | apply _root_.Set.Ioo_subset_Icc_self <;> assumption
  | solve | symm; apply _root_.Set.Ioo_subset_Icc_self <;> assumption

#print axioms recovered_12
alias «inclusion_Ioo_Icc_subset» := recovered_12

lemma recovered_13 {a b : ℝ} (h : a < b) :
    IsDenseInducing
      (Set.inclusion (inclusion_Ioo_Icc_subset : Set.Ioo a b ⊆ Set.Icc a b)) := by
  first
  | exact _root_.isDenseInducing_inclusion_Ioo_Icc
  | exact _root_.isDenseInducing_inclusion_Ioo_Icc (a := a) (b := b) (h := h)
  | solve | apply _root_.isDenseInducing_inclusion_Ioo_Icc <;> assumption
  | solve | symm; apply _root_.isDenseInducing_inclusion_Ioo_Icc <;> assumption

#print axioms recovered_13
alias «denseInducing_subtype_Ioo_Icc» := recovered_13

lemma recovered_14 {a b : ℝ} :
    IsUniformInducing
      (Set.inclusion (inclusion_Ioo_Icc_subset : Set.Ioo a b ⊆ Set.Icc a b)) := by
  classical
  set i :=
    Set.inclusion (inclusion_Ioo_Icc_subset : Set.Ioo a b ⊆ Set.Icc a b)
  have hi_comp :
      IsUniformInducing
        ((fun x : Set.Icc a b => (x : ℝ)) ∘ i) := by
    simpa [i, Set.val_comp_inclusion] using
      (isUniformInducing_val (Set.Ioo a b) :
          IsUniformInducing (Subtype.val : Set.Ioo a b → ℝ))
  exact
    (IsUniformInducing.of_comp_iff
        (f := i)
        (g := fun x : Set.Icc a b => (x : ℝ))
        (isUniformInducing_val (Set.Icc a b))).1 hi_comp
#print axioms recovered_14
alias «uniformInducing_subtype_Ioo_Icc» := recovered_14

lemma recovered_15 {a b : ℝ} {f : ℝ → ℝ}
    (h : a < b) (hf : UniformContinuousOn f (Set.Ioo a b)) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc a b) ∧
      Set.EqOn g f (Set.Ioo a b) ∧
      Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds (g a)) ∧
      Tendsto f (nhdsWithin b (Set.Iio b)) (nhds (g b)) := by
  first
  | exact _root_.Real.uniformContinuousOn_extend_to_Icc
  | exact _root_.Real.uniformContinuousOn_extend_to_Icc (a := a) (b := b) (f := f) (h := h) (hf := hf)
  | solve | apply _root_.Real.uniformContinuousOn_extend_to_Icc <;> assumption
  | solve | symm; apply _root_.Real.uniformContinuousOn_extend_to_Icc <;> assumption

#print axioms recovered_15
alias «uniformContinuousOn_extend_to_Icc» := recovered_15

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
  | exact _root_.Real.uniformContinuousOn_Ioo_iff_limits_extend
  | exact _root_.Real.uniformContinuousOn_Ioo_iff_limits_extend (a := a) (b := b) (h := h) (f := f)
  | solve | apply _root_.Real.uniformContinuousOn_Ioo_iff_limits_extend <;> assumption
  | solve | symm; apply _root_.Real.uniformContinuousOn_Ioo_iff_limits_extend <;> assumption

#print axioms recovered_16
alias «uniformContinuousOn_Ioo_iff_limits_extend» := recovered_16

def recovered_17 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : S, |f x - f y| ≤ K * |(x : ℝ) - (y : ℝ)|

                                                                                     
                                                              

example : @recovered_17 = (by first | exact @_root_.book_lipschitzOn | (apply _root_.book_lipschitzOn <;> assumption) | (intros; apply _root_.book_lipschitzOn <;> assumption)) := rfl
#print axioms recovered_17
abbrev book_lipschitzOn (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : S, |f x - f y| ≤ K * |(x : ℝ) - (y : ℝ)|

                                                                                     
                                                              

lemma recovered_18 {S : Set ℝ} {f : S → ℝ} :
    book_lipschitzOn S f ↔ ∃ K : NNReal, LipschitzWith K f := by
  first
  | exact _root_.book_lipschitzOn_iff_lipschitzWith
  | exact _root_.book_lipschitzOn_iff_lipschitzWith (S := S) (f := f)
  | solve | apply _root_.book_lipschitzOn_iff_lipschitzWith <;> assumption
  | solve | symm; apply _root_.book_lipschitzOn_iff_lipschitzWith <;> assumption

#print axioms recovered_18
alias «book_lipschitzOn_iff_lipschitzWith» := recovered_18

lemma recovered_19 {S : Set ℝ} {f : S → ℝ}
    (hf : book_lipschitzOn S f) : UniformContinuous f := by
  first
  | exact _root_.uniformContinuous_of_book_lipschitzOn
  | exact _root_.uniformContinuous_of_book_lipschitzOn (S := S) (f := f) (hf := hf)
  | solve | apply _root_.uniformContinuous_of_book_lipschitzOn <;> assumption
  | solve | symm; apply _root_.uniformContinuous_of_book_lipschitzOn <;> assumption

#print axioms recovered_19
alias «uniformContinuous_of_book_lipschitzOn» := recovered_19

lemma recovered_20 :
    LipschitzWith (1 : NNReal) fun x : ℝ => Real.sin x := by
  first
  | exact _root_.Real.lipschitzWith_sin
  | solve | apply _root_.Real.lipschitzWith_sin <;> assumption
  | solve | symm; apply _root_.Real.lipschitzWith_sin <;> assumption

#print axioms recovered_20
alias «lipschitzWith_one_real_sin» := recovered_20

lemma recovered_21 :
    LipschitzWith (1 : NNReal) fun x : ℝ => Real.cos x := by
  first
  | exact _root_.Real.lipschitzWith_cos
  | solve | apply _root_.Real.lipschitzWith_cos <;> assumption
  | solve | symm; apply _root_.Real.lipschitzWith_cos <;> assumption

#print axioms recovered_21
alias «lipschitzWith_one_real_cos» := recovered_21

lemma recovered_22 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
  first
  | exact _root_.Real.sqrt_sub_le_sqrt_sub
  | exact _root_.Real.sqrt_sub_le_sqrt_sub (x := x) (y := y) (hx := hx) (hxy := hxy)
  | solve | apply _root_.Real.sqrt_sub_le_sqrt_sub <;> assumption
  | solve | symm; apply _root_.Real.sqrt_sub_le_sqrt_sub <;> assumption

#print axioms recovered_22
alias «sqrt_sub_le_sqrt_sub» := recovered_22

lemma recovered_23 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  first
  | exact _root_.Real.abs_sqrt_sub_le_sqrt_abs
  | exact _root_.Real.abs_sqrt_sub_le_sqrt_abs (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.Real.abs_sqrt_sub_le_sqrt_abs <;> assumption
  | solve | symm; apply _root_.Real.abs_sqrt_sub_le_sqrt_abs <;> assumption

#print axioms recovered_23
alias «abs_sqrt_sub_le_sqrt_abs» := recovered_23

lemma recovered_24 :
    book_lipschitzOn (Set.Ici (1 : ℝ)) (fun x : Set.Ici (1 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.book_lipschitzOn_sqrt_Ici_one
  | solve | apply _root_.book_lipschitzOn_sqrt_Ici_one <;> assumption
  | solve | symm; apply _root_.book_lipschitzOn_sqrt_Ici_one <;> assumption

#print axioms recovered_24
alias «book_lipschitzOn_sqrt_Ici_one» := recovered_24

lemma recovered_25 :
    ¬ book_lipschitzOn (Set.Ici (0 : ℝ)) (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.not_book_lipschitzOn_sqrt_Ici_zero
  | solve | apply _root_.not_book_lipschitzOn_sqrt_Ici_zero <;> assumption
  | solve | symm; apply _root_.not_book_lipschitzOn_sqrt_Ici_zero <;> assumption

#print axioms recovered_25
alias «not_book_lipschitzOn_sqrt_Ici_zero» := recovered_25

lemma recovered_26 :
    UniformContinuous (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  first
  | exact _root_.Real.uniformContinuous_sqrt_Ici_zero
  | solve | apply _root_.Real.uniformContinuous_sqrt_Ici_zero <;> assumption
  | solve | symm; apply _root_.Real.uniformContinuous_sqrt_Ici_zero <;> assumption

#print axioms recovered_26
alias «uniformContinuous_sqrt_Ici_zero» := recovered_26
end Section04
end Chap03



end Recovery_F_9cfd5bee6c41fdd049762953
