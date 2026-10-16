import Lean
import Mathlib
import Analysis2_Tao_2022.Chap08.section02_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7f9f3b987b5d9d38be06d756




section Chap08
section Section02

/-  Helper for Theorem 8.3: every rational number fails a fixed-exponent
Diophantine lower bound with a strictly positive constant. -/

lemma recovered_0
    {τ : ℝ} (p : ℤ) (q : ℕ) (hq : 0 < q) :
    ¬ helperForTheorem_8_3_diophantineExponent τ ((p : ℝ) / (q : ℝ)) := by
  first
  | exact _root_.helperForTheorem_8_3_not_diophantineExponent_of_rat
  | solve | apply _root_.helperForTheorem_8_3_not_diophantineExponent_of_rat <;> assumption

#print axioms recovered_0

lemma recovered_1
    {τ : ℝ} (r : ℚ) :
    (r : ℝ) ∈ {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_rat_mem_complement
  | solve | apply _root_.helperForTheorem_8_3_rat_mem_complement <;> assumption

#print axioms recovered_1

lemma recovered_2
    {τ : ℝ} :
    Set.range ((↑) : ℚ → ℝ) ⊆ {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_range_rat_subset_complement
  | solve | apply _root_.helperForTheorem_8_3_range_rat_subset_complement <;> assumption

#print axioms recovered_2

lemma recovered_3
    {τ : ℝ} (p : ℤ) :
    (p : ℝ) ∈ {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_int_mem_complement
  | solve | apply _root_.helperForTheorem_8_3_int_mem_complement <;> assumption

#print axioms recovered_3

lemma recovered_4
    {τ : ℝ} :
    Set.Nonempty {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_complement_nonempty
  | solve | apply _root_.helperForTheorem_8_3_complement_nonempty <;> assumption

#print axioms recovered_4

lemma recovered_5
    {τ : ℝ} :
    Set.Infinite {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_complement_infinite
  | solve | apply _root_.helperForTheorem_8_3_complement_infinite <;> assumption

#print axioms recovered_5

lemma recovered_6
    {τ x : ℝ} :
    ¬ helperForTheorem_8_3_diophantineExponent τ x ↔
      ∀ c : ℝ, 0 < c →
        ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
          |x - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ τ := by
  first
  | exact _root_.not_diophantineExponent_iff_forall_pos
  | solve | apply _root_.not_diophantineExponent_iff_forall_pos <;> assumption

#print axioms recovered_6

lemma recovered_7
    {τ τ' : ℝ} (hττ' : τ ≤ τ') :
    {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ' x} ⊆
      {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_complement_antitone_in_exponent
  | solve | apply _root_.helperForTheorem_8_3_complement_antitone_in_exponent <;> assumption

#print axioms recovered_7

lemma recovered_8
    {τ τ' : ℝ} (hττ' : τ ≤ τ') :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ' x} ≤
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_volume_complement_antitone_in_exponent
  | solve | apply _root_.helperForTheorem_8_3_volume_complement_antitone_in_exponent <;> assumption

#print axioms recovered_8

lemma recovered_9
    {τ : ℝ} (hτ : 1 < τ)
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  first
  | exact _root_.ae_isDiophantineReal_of_diophantineExponent_gt_one
  | solve | apply _root_.ae_isDiophantineReal_of_diophantineExponent_gt_one <;> assumption

#print axioms recovered_9

lemma recovered_10
    {τ : ℝ} (hτ : 1 < τ)
    (hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) :
    MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.volume_not_isDiophantineReal_zero_of_diophantineExponent_gt_one
  | solve | apply _root_.volume_not_isDiophantineReal_zero_of_diophantineExponent_gt_one <;> assumption

#print axioms recovered_10

lemma recovered_11
    {τ : ℝ} (hτ : 1 < τ)
    (hpair : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_full_measure_pair
  | solve | apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_full_measure_pair <;> assumption

#print axioms recovered_11

lemma recovered_12
    {τ : ℝ} (hτ : 1 < τ)
    (hpair : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.volume_not_isDiophantineReal_zero_of_full_measure_pair
  | solve | apply _root_.volume_not_isDiophantineReal_zero_of_full_measure_pair <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) 0 := by
  first
  | exact _root_.helperForTheorem_8_3_zero_not_diophantineExponent_two
  | solve | apply _root_.helperForTheorem_8_3_zero_not_diophantineExponent_two <;> assumption

#print axioms recovered_13

lemma recovered_14
    (p : ℤ) :
    (p : ℝ) ∈ {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} := by
  first
  | exact _root_.helperForTheorem_8_3_int_mem_complement_two
  | solve | apply _root_.helperForTheorem_8_3_int_mem_complement_two <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    Set.Nonempty {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} := by
  first
  | exact _root_.helperForTheorem_8_3_complement_nonempty_two
  | solve | apply _root_.helperForTheorem_8_3_complement_nonempty_two <;> assumption

#print axioms recovered_15

lemma recovered_16
    (hpair : MeasureTheory.volume
      {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} = 0 ∧
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          helperForTheorem_8_3_diophantineExponent (2 : ℝ) x)) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  first
  | exact _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_full_measure_pair_two
  | solve | apply _root_.helperForTheorem_8_3_ae_isDiophantineReal_of_full_measure_pair_two <;> assumption

#print axioms recovered_16

lemma recovered_17
    (hpair : MeasureTheory.volume
      {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} = 0 ∧
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          helperForTheorem_8_3_diophantineExponent (2 : ℝ) x)) :
    MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.volume_not_isDiophantineReal_zero_of_full_measure_pair_two
  | solve | apply _root_.volume_not_isDiophantineReal_zero_of_full_measure_pair_two <;> assumption

#print axioms recovered_17

lemma recovered_18
    (hpair : MeasureTheory.volume
      {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} = 0 ∧
        (∀ᵐ x : ℝ ∂MeasureTheory.volume,
          helperForTheorem_8_3_diophantineExponent (2 : ℝ) x)) :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ∧
      MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_consequences_of_full_measure_pair_two
  | solve | apply _root_.helperForTheorem_8_3_consequences_of_full_measure_pair_two <;> assumption

#print axioms recovered_18

lemma recovered_19
    (hall :
      ∀ τ : ℝ, 1 < τ →
        MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
          (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent (2 : ℝ) x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume,
        helperForTheorem_8_3_diophantineExponent (2 : ℝ) x) := by
  first
  | exact _root_.full_measure_pair_two_of_universal_exponent_claim
  | solve | apply _root_.full_measure_pair_two_of_universal_exponent_claim <;> assumption

#print axioms recovered_19

lemma recovered_20
    (hall :
      ∀ τ : ℝ, 1 < τ →
        MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
          (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x := by
  first
  | exact _root_.ae_isDiophantineReal_of_universal_exponent_claim
  | solve | apply _root_.ae_isDiophantineReal_of_universal_exponent_claim <;> assumption

#print axioms recovered_20

lemma recovered_21
    (hall :
      ∀ τ : ℝ, 1 < τ →
        MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
          (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.volume_not_isDiophantineReal_zero_of_universal_exponent_claim
  | solve | apply _root_.volume_not_isDiophantineReal_zero_of_universal_exponent_claim <;> assumption

#print axioms recovered_21

lemma recovered_22
    (hall :
      ∀ τ : ℝ, 1 < τ →
        MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
          (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ∧
      MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_consequences_of_universal_fixed_exponent_claim
  | solve | apply _root_.helperForTheorem_8_3_consequences_of_universal_fixed_exponent_claim <;> assumption

#print axioms recovered_22

lemma recovered_23
    {τ : ℝ} (hτ : 1 < τ)
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) := by
  first
  | exact _root_.helperForTheorem_8_3_ae_consequences_of_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_ae_consequences_of_volume_complement_zero <;> assumption

#print axioms recovered_23

lemma recovered_24
    {τ : ℝ} (hτ : 1 < τ)
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) := by
  first
  | exact _root_.helperForTheorem_8_3_full_measure_pair_of_hτ_and_volume_complement_zero
  | solve | apply _root_.helperForTheorem_8_3_full_measure_pair_of_hτ_and_volume_complement_zero <;> assumption

#print axioms recovered_24

lemma recovered_25
    {τ : ℝ} (hτ : 1 < τ) :
    (MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ↔
      MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.full_measure_pair_iff_volume_complement_zero
  | solve | apply _root_.full_measure_pair_iff_volume_complement_zero <;> assumption

#print axioms recovered_25

lemma recovered_26
    {τ : ℝ} (hτ : 1 < τ)
    (hnull : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0) :
    (MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) := by
  first
  | exact _root_.target_pair_and_ae_isDiophantineReal_of_null_complement
  | solve | apply _root_.target_pair_and_ae_isDiophantineReal_of_null_complement <;> assumption

#print axioms recovered_26

lemma recovered_27
    {τ : ℝ} (hτ : 1 < τ) :
    (MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ↔
      ((MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
        (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) ∧
        (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x)) := by
  first
  | exact _root_.target_pair_iff_target_pair_and_ae_isDiophantineReal
  | solve | apply _root_.target_pair_iff_target_pair_and_ae_isDiophantineReal <;> assumption

#print axioms recovered_27

lemma recovered_28
    {τ : ℝ} (hτ : 1 < τ)
    (hpair : MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x)) :
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDiophantineReal x) ∧
      MeasureTheory.volume {x : ℝ | ¬ IsDiophantineReal x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_consequences_of_target_pair
  | solve | apply _root_.helperForTheorem_8_3_consequences_of_target_pair <;> assumption

#print axioms recovered_28

lemma recovered_29
    {τ x : ℝ} (hτ : 0 ≤ τ)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → q ≤ N →
        c / (q : ℝ) ^ τ ≤ |x - (p : ℝ) / (q : ℝ)| := by
  first
  | exact _root_.positive_lower_bound_for_denominators_nonrat
  | solve | apply _root_.positive_lower_bound_for_denominators_nonrat <;> assumption

#print axioms recovered_29

lemma recovered_30
    {τ x : ℝ} (hτ : 0 ≤ τ)
    (hx_nonrat : x ∉ Set.range ((↑) : ℚ → ℝ))
    (hnot : ¬ helperForTheorem_8_3_diophantineExponent τ x) :
    LiouvilleWith τ x := by
  first
  | exact _root_.helperForTheorem_8_3_liouvilleWith_of_not_diophantineExponent_nonrat
  | solve | apply _root_.helperForTheorem_8_3_liouvilleWith_of_not_diophantineExponent_nonrat <;> assumption

#print axioms recovered_30

lemma recovered_31
    {τ : ℝ} (hτ : 0 ≤ τ) :
    {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} ⊆
      Set.range ((↑) : ℚ → ℝ) ∪ {x : ℝ | LiouvilleWith τ x} := by
  first
  | exact _root_.helperForTheorem_8_3_complement_subset_rat_or_liouvilleWith
  | solve | apply _root_.helperForTheorem_8_3_complement_subset_rat_or_liouvilleWith <;> assumption

#print axioms recovered_31

lemma recovered_32
    {τ : ℝ} (hτ : 2 < τ) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 := by
  first
  | exact _root_.helperForTheorem_8_3_volume_complement_zero_of_gt_two
  | solve | apply _root_.helperForTheorem_8_3_volume_complement_zero_of_gt_two <;> assumption

#print axioms recovered_32

theorem recovered_33
    {τ : ℝ} (hτ : 2 < τ) :
    MeasureTheory.volume {x : ℝ | ¬ helperForTheorem_8_3_diophantineExponent τ x} = 0 ∧
      (∀ᵐ x : ℝ ∂MeasureTheory.volume, helperForTheorem_8_3_diophantineExponent τ x) := by
  first
  | exact _root_.theorem_8_3_full_measure_diophantine_exponent
  | solve | apply _root_.theorem_8_3_full_measure_diophantine_exponent <;> assumption

#print axioms recovered_33

lemma recovered_34 :
    (∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 1)) ≠ ⊤ := by
  first
  | exact _root_.helperForProposition_8_7_geometric_series_ne_top
  | solve | apply _root_.helperForProposition_8_7_geometric_series_ne_top <;> assumption

#print axioms recovered_34

lemma recovered_35
    (f : ℕ → ℝ → ℝ)
    (hmeas : ∀ n : ℕ, AEMeasurable (f n) MeasureTheory.volume)
    (hintegral :
      ∀ n : ℕ, 1 ≤ n →
        (∫⁻ x : ℝ, ENNReal.ofReal (f n x) ∂MeasureTheory.volume) ≤
          (1 / 4 : ENNReal) ^ n)
    (n : ℕ) :
    MeasureTheory.volume
        {x : ℝ | ((1 / 2 : ENNReal) ^ (n + 1)) ≤ ENNReal.ofReal (f (n + 1) x)} ≤
      ((1 / 2 : ENNReal) ^ (n + 1)) := by
  first
  | exact _root_.helperForProposition_8_7_superlevel_measure_bound
  | solve | apply _root_.helperForProposition_8_7_superlevel_measure_bound <;> assumption

#print axioms recovered_35

lemma recovered_36
    (A : ℕ → Set ℝ)
    (hA : ∀ n : ℕ, MeasureTheory.volume (A n) ≤ (1 / 2 : ENNReal) ^ (n + 1)) :
    MeasureTheory.volume (Filter.limsup A Filter.atTop) = 0 := by
  first
  | exact _root_.helperForProposition_8_7_volume_limsup_zero
  | solve | apply _root_.helperForProposition_8_7_volume_limsup_zero <;> assumption

#print axioms recovered_36

lemma recovered_37
    (f : ℕ → ℝ → ℝ)
    (hnonneg : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ f n x)
    (x : ℝ)
    (hx : x ∉ Filter.limsup
      (fun n : ℕ => {y : ℝ | ((1 / 2 : ENNReal) ^ (n + 1)) ≤ ENNReal.ofReal (f (n + 1) y)})
      Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop, f (n + 1) x ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_8_7_eventually_upper_bound_outside_limsup
  | solve | apply _root_.helperForProposition_8_7_eventually_upper_bound_outside_limsup <;> assumption

#print axioms recovered_37

lemma recovered_38
    (f : ℕ → ℝ → ℝ)
    (x : ℝ)
    (hnonneg : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ f n y)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, f (n + 1) x ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_8_7_tendsto_shifted_then_unshift
  | solve | apply _root_.helperForProposition_8_7_tendsto_shifted_then_unshift <;> assumption

#print axioms recovered_38

theorem recovered_39
    (f : ℕ → ℝ → ℝ)
    (hmeas : ∀ n : ℕ, AEMeasurable (f n) MeasureTheory.volume)
    (hnonneg : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ f n x)
    (hintegral :
      ∀ n : ℕ, 1 ≤ n →
        (∫⁻ x : ℝ, ENNReal.ofReal (f n x) ∂MeasureTheory.volume) ≤
          (1 / 4 : ENNReal) ^ n) :
    ∀ ε : ℝ, 0 < ε →
      ∃ E : Set ℝ,
        MeasurableSet E ∧
        MeasureTheory.volume E ≤ ENNReal.ofReal ε ∧
        ∀ x ∈ Eᶜ, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.proposition_8_7_tendsto_zero_outside_small_exceptional_set
  | solve | apply _root_.proposition_8_7_tendsto_zero_outside_small_exceptional_set <;> assumption

#print axioms recovered_39

lemma recovered_40
    (f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (f n)) :
    ∀ n : ℕ, MeasureTheory.StronglyMeasurable (f n) := by
  first
  | exact _root_.helperForTheorem_8_4_stronglyMeasurable_seq_on_Icc
  | solve | apply _root_.helperForTheorem_8_4_stronglyMeasurable_seq_on_Icc <;> assumption

#print axioms recovered_40

lemma recovered_41
    (f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ)
    (hlim : ∀ x : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds 0)) :
    ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂MeasureTheory.volume,
      Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop
        (nhds ((fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ)) x)) := by
  first
  | exact _root_.helperForTheorem_8_4_ae_tendsto_zero_on_Icc
  | solve | apply _root_.helperForTheorem_8_4_ae_tendsto_zero_on_Icc <;> assumption

#print axioms recovered_41

lemma recovered_42
    (f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (f n))
    (hlim : ∀ x : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Set.Icc (0 : ℝ) 1),
      MeasurableSet E ∧
      MeasureTheory.volume E ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn (fun n : ℕ => f n) (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ))
        Filter.atTop Eᶜ := by
  first
  | exact _root_.helperForTheorem_8_4_apply_mathlib_egorov_finite_measure
  | solve | apply _root_.helperForTheorem_8_4_apply_mathlib_egorov_finite_measure <;> assumption

#print axioms recovered_42

theorem recovered_43
    (f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (f n))
    (hnonneg : ∀ n : ℕ, ∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ f n x)
    (hlim : ∀ x : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ E : Set (Set.Icc (0 : ℝ) 1),
        MeasurableSet E ∧
        MeasureTheory.volume E ≤ ENNReal.ofReal ε ∧
        TendstoUniformlyOn (fun n : ℕ => f n) (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ))
          Filter.atTop Eᶜ := by
  first
  | exact _root_.theorem_8_4_egoroff_on_unit_interval
  | solve | apply _root_.theorem_8_4_egoroff_on_unit_interval <;> assumption

#print axioms recovered_43

lemma recovered_44
    (n m : ℕ) :
    (((if m + 1 = n + 1 then (1 : NNReal) else 0) : NNReal) : ℝ) =
      (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ) := by
  first
  | exact _root_.helperForProposition_8_8_shiftedDiagonal_term_eq_ite_eq
  | solve | apply _root_.helperForProposition_8_8_shiftedDiagonal_term_eq_ite_eq <;> assumption

#print axioms recovered_44

lemma recovered_45
    (n : ℕ) :
    HasSum (fun m : ℕ => (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ)) 1 := by
  first
  | exact _root_.helperForProposition_8_8_row_hasSum_one
  | solve | apply _root_.helperForProposition_8_8_row_hasSum_one <;> assumption

#print axioms recovered_45

lemma recovered_46
    (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (((if n = m then (1 : NNReal) else 0) : NNReal) : ℝ))
      Filter.atTop (nhds 0) := by
  first
  | exact _root_.helperForProposition_8_8_column_tendsto_zero
  | solve | apply _root_.helperForProposition_8_8_column_tendsto_zero <;> assumption

#print axioms recovered_46

lemma recovered_47 :
    Filter.Tendsto
      (fun n : ℕ => ∑' m : ℕ, (((if m = n then (1 : NNReal) else 0) : NNReal) : ℝ))
      Filter.atTop (nhds 1) := by
  first
  | exact _root_.helperForProposition_8_8_rowSum_tendsto_one
  | solve | apply _root_.helperForProposition_8_8_rowSum_tendsto_one <;> assumption

#print axioms recovered_47

lemma recovered_48 :
    (∑' _ : ℕ, (0 : ℝ)) = 0 := by
  first
  | exact _root_.helperForProposition_8_8_tsum_of_pointwise_limits_eq_zero
  | solve | apply _root_.helperForProposition_8_8_tsum_of_pointwise_limits_eq_zero <;> assumption

#print axioms recovered_48

theorem recovered_49 :
    ∃ f : ℕ × ℕ → NNReal,
      (∃ C : NNReal, ∀ n m : ℕ, f (n, m) ≤ C) ∧
      (∀ n : ℕ, Summable (fun m : ℕ => (f (n, m + 1) : ℝ))) ∧
      (∀ m : ℕ, ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => (f (n, m + 1) : ℝ)) Filter.atTop (nhds l)) ∧
      (∃ g : ℕ → ℝ,
        (∀ m : ℕ, Filter.Tendsto (fun n : ℕ => (f (n, m + 1) : ℝ)) Filter.atTop (nhds (g m))) ∧
        Summable g ∧
        (∃ L : ℝ,
          Filter.Tendsto (fun n : ℕ => ∑' m : ℕ, (f (n, m + 1) : ℝ)) Filter.atTop (nhds L) ∧
          L ≠ ∑' m : ℕ, g m)) := by
  first
  | exact _root_.prop_8_8_exists_noncommuting_limit_and_series
  | solve | apply _root_.prop_8_8_exists_noncommuting_limit_and_series <;> assumption

#print axioms recovered_49
end Section02
end Chap08



end Recovery_F_7f9f3b987b5d9d38be06d756
