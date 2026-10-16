import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section02_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_05fb44a34cc56e7cc350e77c




open scoped BigOperators

section Chap07
section Section02

/-  Proposition 7.5: for the one-dimensional outer measure `m*` on `ℝ`,
`m*(ℝ \ ℚ) = +∞` and `m*([0,1] \ ℚ) = 1`. -/

theorem recovered_0 :
    oneDimensionalOuterMeasure ((Set.univ : Set ℝ) \ Set.range ((↑) : ℚ → ℝ)) = ⊤ ∧
      oneDimensionalOuterMeasure (Set.Icc (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) = 1 := by
  first
  | exact _root_.proposition_7_5
  | solve | apply _root_.proposition_7_5 <;> assumption

#print axioms recovered_0

lemma recovered_1 :
    ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Icc (0 : ℝ) 1) =
      Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) := by
  first
  | exact _root_.helperForProposition_7_6_segmentImage_eq_Icc_prodSingleton
  | solve | apply _root_.helperForProposition_7_6_segmentImage_eq_Icc_prodSingleton <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    Set.range (fun x : ℝ => (x, (0 : ℝ))) =
      Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) := by
  first
  | exact _root_.helperForProposition_7_6_range_eq_univ_prodSingleton
  | solve | apply _root_.helperForProposition_7_6_range_eq_univ_prodSingleton <;> assumption

#print axioms recovered_2

lemma recovered_3 (s : Set ℝ) :
    ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
      (s ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0 := by
  first
  | exact _root_.helperForProposition_7_6_outerMeasure_prodSingleton_zero
  | solve | apply _root_.helperForProposition_7_6_outerMeasure_prodSingleton_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
        ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Icc (0 : ℝ) 1) = 0 ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
        (Set.range (fun x : ℝ => (x, (0 : ℝ)))) = 0 := by
  first
  | exact _root_.proposition_7_6
  | solve | apply _root_.proposition_7_6 <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    ∀ i : Fin (n + m), Fin.append U.lower V.lower i ≤ Fin.append U.upper V.upper i := by
  first
  | exact _root_.helperForProposition_7_7_productOpenBox_lower_le_upper
  | solve | apply _root_.helperForProposition_7_7_productOpenBox_lower_le_upper <;> assumption

#print axioms recovered_5

def recovered_6
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) : OpenBox (n + m) :=
  { lower := Fin.append U.lower V.lower
    upper := Fin.append U.upper V.upper
    lower_le_upper := helperForProposition_7_7_productOpenBox_lower_le_upper U V }

/-  Helper for Proposition 7.7: the set of the product box is the preimage of the Cartesian
product under coordinate splitting. -/

example : @recovered_6 = @_root_.helperForProposition_7_7_productOpenBox := rfl
#print axioms recovered_6

lemma recovered_7
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    (helperForProposition_7_7_productOpenBox U V).toSet =
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (U.toSet ×ˢ V.toSet)) := by
  first
  | exact _root_.helperForProposition_7_7_productOpenBox_toSet
  | solve | apply _root_.helperForProposition_7_7_productOpenBox_toSet <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    ENNReal.ofReal ((helperForProposition_7_7_productOpenBox U V).volume) =
      ENNReal.ofReal U.volume * ENNReal.ofReal V.volume := by
  first
  | exact _root_.helperForProposition_7_7_productOpenBox_volume_mul
  | solve | apply _root_.helperForProposition_7_7_productOpenBox_volume_mul <;> assumption

#print axioms recovered_8

lemma recovered_9
    {n m : ℕ} (C : ℕ → OpenBox n) (D : ℕ → OpenBox m) :
    (∑' k : ℕ,
      ENNReal.ofReal
        ((helperForProposition_7_7_productOpenBox (C k.unpair.1) (D k.unpair.2)).volume)) =
      (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
        (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
  first
  | exact _root_.helperForProposition_7_7_tsum_unpair_productCover
  | solve | apply _root_.helperForProposition_7_7_tsum_unpair_productCover <;> assumption

#print axioms recovered_9

lemma recovered_10
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (C : ℕ → OpenBox n) (D : ℕ → OpenBox m)
    (hA : IsCoveredByBoxes A C) (hB : IsCoveredByBoxes B D) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
        (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
  first
  | exact _root_.helperForProposition_7_7_fixedCovers_bound
  | solve | apply _root_.helperForProposition_7_7_fixedCovers_bound <;> assumption

#print axioms recovered_10

lemma recovered_11
    (S : Set ENNReal) (hS : sInf S ≠ ⊤) :
    ∃ x ∈ S, x ≠ ⊤ := by
  first
  | exact _root_.helperForProposition_7_7_exists_nonTop_of_sInf_ne_top
  | solve | apply _root_.helperForProposition_7_7_exists_nonTop_of_sInf_ne_top <;> assumption

#print axioms recovered_11

lemma recovered_12
    {a : ENNReal} {SA SB : Set ENNReal}
    (hRect : ∀ r ∈ SA, ∀ s ∈ SB, a ≤ r * s)
    (hAfinite : ∃ r ∈ SA, r ≠ ⊤)
    (hBfinite : ∃ s ∈ SB, s ≠ ⊤) :
    a ≤ sInf SA * sInf SB := by
  first
  | exact _root_.helperForProposition_7_7_sInfProduct_of_rectBounds_finiteWitness
  | solve | apply _root_.helperForProposition_7_7_sInfProduct_of_rectBounds_finiteWitness <;> assumption

#print axioms recovered_12

lemma recovered_13
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    sInf
        {r : ENNReal | ∃ S : ℕ → Set (Fin d → ℝ), Ω ⊆ ⋃ i : ℕ, S i ∧
          r = ∑' i : ℕ, boxOuterMeasureCoverCost d (S i)}
      = ⨅ S : ℕ → Set (Fin d → ℝ), ⨅ (_ : Ω ⊆ ⋃ i : ℕ, S i),
          ∑' i : ℕ, boxOuterMeasureCoverCost d (S i) := by
  first
  | exact _root_.helperForProposition_7_7_sInf_setCoverCost_eq_iInf
  | solve | apply _root_.helperForProposition_7_7_sInf_setCoverCost_eq_iInf <;> assumption

#print axioms recovered_13

lemma recovered_14
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) (x : Fin b → ℝ) :
    x ∈ cast (congrArg (fun t => Set (Fin t → ℝ)) h) s ↔
      (fun i : Fin a => x (Fin.cast h i)) ∈ s := by
  first
  | exact _root_.helperForProposition_7_7_mem_cast_set_iff_aux
  | solve | apply _root_.helperForProposition_7_7_mem_cast_set_iff_aux <;> assumption

#print axioms recovered_14

lemma recovered_15
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) :
    boxOuterMeasure b (cast (congrArg (fun t => Set (Fin t → ℝ)) h) s) =
      boxOuterMeasure a s := by
  first
  | exact _root_.helperForProposition_7_7_boxOuterMeasure_cast_eq_aux
  | solve | apply _root_.helperForProposition_7_7_boxOuterMeasure_cast_eq_aux <;> assumption

#print axioms recovered_15

lemma recovered_16
    (m : ℕ) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (0 + m)
      ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
        ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) =
      boxOuterMeasure m B := by
  first
  | exact _root_.helperForProposition_7_7_zeroLeftDim_preimage_univ_prod_aux
  | solve | apply _root_.helperForProposition_7_7_zeroLeftDim_preimage_univ_prod_aux <;> assumption

#print axioms recovered_16

lemma recovered_17
    (n : ℕ) (A : Set (Fin n → ℝ)) :
    boxOuterMeasure (n + 0)
      ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
        (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) =
      boxOuterMeasure n A := by
  first
  | exact _root_.helperForProposition_7_7_zeroRightDim_preimage_prod_univ_aux
  | solve | apply _root_.helperForProposition_7_7_zeroRightDim_preimage_prod_univ_aux <;> assumption

#print axioms recovered_17

lemma recovered_18
    (k : ℕ) :
    -((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
  first
  | exact _root_.helperForProposition_7_7_standardOpenBox_lower_le_upper_aux
  | solve | apply _root_.helperForProposition_7_7_standardOpenBox_lower_le_upper_aux <;> assumption

#print axioms recovered_18

def recovered_19 (d k : ℕ) : OpenBox (d + 1) :=
  { lower := fun _ => -((k : ℝ) + 1)
    upper := fun _ => (k : ℝ) + 1
    lower_le_upper := fun _ => helperForProposition_7_7_standardOpenBox_lower_le_upper_aux k }

/-  Auxiliary cover of `ℝ^(d+1)` by standard boxes. -/

example : @recovered_19 = @_root_.helperForProposition_7_7_standardOpenBox_aux := rfl
#print axioms recovered_19

lemma recovered_20
    (d : ℕ) :
    (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆
      ⋃ k : ℕ, (helperForProposition_7_7_standardOpenBox_aux d k).toSet := by
  first
  | exact _root_.helperForProposition_7_7_standardOpenBoxes_cover_univ_posDim_aux
  | solve | apply _root_.helperForProposition_7_7_standardOpenBoxes_cover_univ_posDim_aux <;> assumption

#print axioms recovered_20

lemma recovered_21
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (S : ℕ → Set (Fin n → ℝ))
    (hAcover : A ⊆ ⋃ k : ℕ, S k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (S k ×ˢ B)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_right_aux
  | solve | apply _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_right_aux <;> assumption

#print axioms recovered_21

lemma recovered_22
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (T : ℕ → Set (Fin m → ℝ))
    (hBcover : B ⊆ ⋃ k : ℕ, T k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ T k)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_left_aux
  | solve | apply _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_left_aux <;> assumption

#print axioms recovered_22

lemma recovered_23
    (d m : ℕ) (U : OpenBox (d + 1)) (B : Set (Fin m → ℝ))
    (hBcost0 : boxOuterMeasureCoverCost m B = 0) :
    boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (U.toSet ×ˢ B)) = 0 := by
  first
  | exact _root_.productSlice_zero_of_rightCoverCostZero
  | solve | apply _root_.productSlice_zero_of_rightCoverCostZero <;> assumption

#print axioms recovered_23

lemma recovered_24
    (n d : ℕ) (A : Set (Fin n → ℝ)) (V : OpenBox (d + 1))
    (hAcost0 : boxOuterMeasureCoverCost n A = 0) :
    boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ V.toSet)) = 0 := by
  first
  | exact _root_.productSlice_zero_of_leftCoverCostZero
  | solve | apply _root_.productSlice_zero_of_leftCoverCostZero <;> assumption

#print axioms recovered_24

lemma recovered_25
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hBcost0 : boxOuterMeasureCoverCost m B = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_rightFactor_zero_product_of_coverCostZero_aux
  | solve | apply _root_.helperForProposition_7_7_rightFactor_zero_product_of_coverCostZero_aux <;> assumption

#print axioms recovered_25

lemma recovered_26
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAcost0 : boxOuterMeasureCoverCost n A = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_leftFactor_zero_product_of_coverCostZero_aux
  | solve | apply _root_.helperForProposition_7_7_leftFactor_zero_product_of_coverCostZero_aux <;> assumption

#print axioms recovered_26

lemma recovered_27
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
  first
  | exact _root_.helperForProposition_7_7_coverCost_rect_bound
  | solve | apply _root_.helperForProposition_7_7_coverCost_rect_bound <;> assumption

#print axioms recovered_27

lemma recovered_28
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (S : ℕ → Set (Fin n → ℝ)) (T : ℕ → Set (Fin m → ℝ))
    (hA : A ⊆ ⋃ i : ℕ, S i) (hB : B ⊆ ⋃ j : ℕ, T j) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      (∑' i : ℕ, boxOuterMeasureCoverCost n (S i)) *
        (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := by
  first
  | exact _root_.helperForProposition_7_7_setCovers_bound
  | solve | apply _root_.helperForProposition_7_7_setCovers_bound <;> assumption

#print axioms recovered_28

lemma recovered_29
    (k : ℕ) :
    -((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
  first
  | exact _root_.helperForProposition_7_7_standardOpenBox_lower_le_upper
  | solve | apply _root_.helperForProposition_7_7_standardOpenBox_lower_le_upper <;> assumption

#print axioms recovered_29

def recovered_30 (d k : ℕ) : OpenBox (d + 1) :=
  { lower := fun _ => -((k : ℝ) + 1)
    upper := fun _ => (k : ℝ) + 1
    lower_le_upper := fun _ => helperForProposition_7_7_standardOpenBox_lower_le_upper k }

/-  Helper for Proposition 7.7: standard positive-dimensional boxes cover all of `ℝ^(d+1)`. -/

example : @recovered_30 = @_root_.helperForProposition_7_7_standardOpenBox := rfl
#print axioms recovered_30

lemma recovered_31
    (d : ℕ) :
    (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆
      ⋃ k : ℕ, (helperForProposition_7_7_standardOpenBox d k).toSet := by
  first
  | exact _root_.helperForProposition_7_7_standardOpenBoxes_cover_univ_posDim
  | solve | apply _root_.helperForProposition_7_7_standardOpenBoxes_cover_univ_posDim <;> assumption

#print axioms recovered_31

lemma recovered_32
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (S : ℕ → Set (Fin n → ℝ))
    (hAcover : A ⊆ ⋃ k : ℕ, S k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (S k ×ˢ B)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_right
  | solve | apply _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_right <;> assumption

#print axioms recovered_32

lemma recovered_33
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (T : ℕ → Set (Fin m → ℝ))
    (hBcover : B ⊆ ⋃ k : ℕ, T k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ T k)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_left
  | solve | apply _root_.helperForProposition_7_7_union_of_zeroProductSlices_zero_left <;> assumption

#print axioms recovered_33

lemma recovered_34
    (d m : ℕ) (U : OpenBox (d + 1)) (B : Set (Fin m → ℝ))
    (hBzero : boxOuterMeasure m B = 0) :
    boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (U.toSet ×ˢ B)) = 0 := by
  first
  | exact _root_.productSlice_zero_of_rightZero
  | solve | apply _root_.productSlice_zero_of_rightZero <;> assumption

#print axioms recovered_34

lemma recovered_35
    (n d : ℕ) (A : Set (Fin n → ℝ)) (V : OpenBox (d + 1))
    (hAzero : boxOuterMeasure n A = 0) :
    boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ V.toSet)) = 0 := by
  first
  | exact _root_.productSlice_zero_of_leftZero
  | solve | apply _root_.productSlice_zero_of_leftZero <;> assumption

#print axioms recovered_35

lemma recovered_36
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) (x : Fin b → ℝ) :
    x ∈ cast (congrArg (fun t => Set (Fin t → ℝ)) h) s ↔
      (fun i : Fin a => x (Fin.cast h i)) ∈ s := by
  first
  | exact _root_.helperForProposition_7_7_mem_cast_set_iff
  | solve | apply _root_.helperForProposition_7_7_mem_cast_set_iff <;> assumption

#print axioms recovered_36

lemma recovered_37
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) :
    boxOuterMeasure b (cast (congrArg (fun t => Set (Fin t → ℝ)) h) s) =
      boxOuterMeasure a s := by
  first
  | exact _root_.helperForProposition_7_7_boxOuterMeasure_cast_eq
  | solve | apply _root_.helperForProposition_7_7_boxOuterMeasure_cast_eq <;> assumption

#print axioms recovered_37

lemma recovered_38
    (m : ℕ) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (0 + m)
      ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
        ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) =
      boxOuterMeasure m B := by
  first
  | exact _root_.helperForProposition_7_7_zeroLeftDim_preimage_univ_prod
  | solve | apply _root_.helperForProposition_7_7_zeroLeftDim_preimage_univ_prod <;> assumption

#print axioms recovered_38

lemma recovered_39
    (n : ℕ) (A : Set (Fin n → ℝ)) :
    boxOuterMeasure (n + 0)
      ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
        (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) =
      boxOuterMeasure n A := by
  first
  | exact _root_.helperForProposition_7_7_zeroRightDim_preimage_prod_univ
  | solve | apply _root_.helperForProposition_7_7_zeroRightDim_preimage_prod_univ <;> assumption

#print axioms recovered_39

lemma recovered_40
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hBzero : boxOuterMeasure m B = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_rightFactor_zero_product
  | solve | apply _root_.helperForProposition_7_7_rightFactor_zero_product <;> assumption

#print axioms recovered_40

lemma recovered_41
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAzero : boxOuterMeasure n A = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  first
  | exact _root_.helperForProposition_7_7_leftFactor_zero_product
  | solve | apply _root_.helperForProposition_7_7_leftFactor_zero_product <;> assumption

#print axioms recovered_41

lemma recovered_42
    {a : ENNReal} {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {SA SB : Set ENNReal}
    (hAeq : boxOuterMeasure n A = sInf SA)
    (hBeq : boxOuterMeasure m B = sInf SB)
    (hRect : ∀ r ∈ SA, ∀ s ∈ SB, a ≤ r * s)
    (hA_top : boxOuterMeasure n A ≠ ⊤)
    (hB_top : boxOuterMeasure m B ≠ ⊤) :
    a ≤ boxOuterMeasure n A * boxOuterMeasure m B := by
  first
  | exact _root_.helperForProposition_7_7_nonTop_branch_finish
  | solve | apply _root_.helperForProposition_7_7_nonTop_branch_finish <;> assumption

#print axioms recovered_42

theorem recovered_43
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ B)) ≤
      boxOuterMeasure n A * boxOuterMeasure m B := by
  first
  | exact _root_.proposition_7_7
  | solve | apply _root_.proposition_7_7 <;> assumption

#print axioms recovered_43
end Section02
end Chap07



end Recovery_F_05fb44a34cc56e7cc350e77c
