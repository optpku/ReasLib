import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section05_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7933d017614966d17595dc7d



section Chap07
section Section05

/-  Definition 7.6 (Measurable function): let `n, m ∈ ℕ`, let `Ω ⊆ ℝ^n`, and let
`f : Ω → ℝ^m`. The function `f` is (Lebesgue) measurable if for every open set
`V ⊆ ℝ^m`, there exists a Lebesgue measurable set `E ⊆ ℝ^n` such that the preimage
`{x ∈ Ω | f x ∈ V}` equals `Ω ∩ E` as a subset of `ℝ^n`. -/

def recovered_0 (n m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V →
      ∃ E : Set (EuclideanSpace ℝ (Fin n)),
        MeasureTheory.NullMeasurableSet E
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
          Subtype.val '' (f ⁻¹' V) = Ω ∩ E

/-  Lemma 7.10: if `Ω ⊆ ℝ^n` is Lebesgue measurable and `f : Ω → ℝ^m` is continuous
for the subspace topology on `Ω`, then for every Borel set `B ⊆ ℝ^m`, the set
`{x ∈ Ω | f x ∈ B}` is Lebesgue measurable in `ℝ^n`. -/

example : @recovered_0 = @_root_.IsLebesgueMeasurableFunction := rfl
#print axioms recovered_0

theorem recovered_1
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hf : Continuous f) :
    ∀ B : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet B →
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' B))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.MeasureTheory.continuous_preimage_borel_nullMeasurable
  | solve | apply _root_.MeasureTheory.continuous_preimage_borel_nullMeasurable <;> assumption

#print axioms recovered_1

lemma recovered_2
    {m : ℕ} (a b : Fin m → ℝ) :
    IsOpen ({x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}) := by
  first
  | exact _root_.helperForLemma_7_11_openBox_isOpen
  | solve | apply _root_.helperForLemma_7_11_openBox_isOpen <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' V) ⊆ Ω := by
  first
  | exact _root_.helperForLemma_7_11_preimageImage_subset
  | solve | apply _root_.helperForLemma_7_11_preimageImage_subset <;> assumption

#print axioms recovered_3

lemma recovered_4
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' Vᶜ) = Ω \ (Subtype.val '' (f ⁻¹' V)) := by
  first
  | exact _root_.helperForLemma_7_11_preimageImage_compl
  | solve | apply _root_.helperForLemma_7_11_preimageImage_compl <;> assumption

#print axioms recovered_4

lemma recovered_5
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : ℕ → Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' (⋃ i, V i)) = ⋃ i, (Subtype.val '' (f ⁻¹' V i)) := by
  first
  | exact _root_.helperForLemma_7_11_preimageImage_iUnion
  | solve | apply _root_.helperForLemma_7_11_preimageImage_iUnion <;> assumption

#print axioms recovered_5

def recovered_6 (m : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin m))) :=
  {B : Set (EuclideanSpace ℝ (Fin m)) |
    ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}}

/-  Helper for Lemma 7.11: finite-coordinate open cylinders in `ℝ^m` form a basis family. -/

example : @recovered_6 = @_root_.helperForLemma_7_11_openBoxFamily := rfl
#print axioms recovered_6

def recovered_7 (m : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin m))) :=
  {S : Set (EuclideanSpace ℝ (Fin m)) |
    ∃ U : Fin m → Set ℝ, ∃ F : Finset (Fin m),
      (∀ i, i ∈ F → IsOpen (U i)) ∧
        S = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, i ∈ F → x i ∈ U i}}

/-  Helper for Lemma 7.11: finite-coordinate open cylinders are a topological basis on `ℝ^m`. -/

example : @recovered_7 = @_root_.helperForLemma_7_11_cylinderOpenFamily := rfl
#print axioms recovered_7

lemma recovered_8
    {m : ℕ} :
    TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_cylinderOpenFamily m) := by
  first
  | exact _root_.helperForLemma_7_11_cylinderOpen_isTopologicalBasis
  | solve | apply _root_.helperForLemma_7_11_cylinderOpen_isTopologicalBasis <;> assumption

#print axioms recovered_8

lemma recovered_9
    {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    (hS : S ∈ helperForLemma_7_11_cylinderOpenFamily m) (hx : x ∈ S) :
    ∃ a b : Fin m → ℝ,
      x ∈ {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < y i ∧ y i < b i} ∧
      {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < y i ∧ y i < b i} ⊆ S := by
  first
  | exact _root_.helperForLemma_7_11_openBox_refines_cylinder
  | solve | apply _root_.helperForLemma_7_11_openBox_refines_cylinder <;> assumption

#print axioms recovered_9

lemma recovered_10
    {m : ℕ} :
    TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_openBoxFamily m) := by
  first
  | exact _root_.helperForLemma_7_11_openBox_isTopologicalBasis
  | solve | apply _root_.helperForLemma_7_11_openBox_isTopologicalBasis <;> assumption

#print axioms recovered_10

lemma recovered_11
    {m : ℕ} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hV : IsOpen V) :
    @MeasurableSet (EuclideanSpace ℝ (Fin m))
      (MeasurableSpace.generateFrom
        {B : Set (EuclideanSpace ℝ (Fin m)) |
          ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
            ∀ i : Fin m, a i < x i ∧ x i < b i}}) V := by
  first
  | exact _root_.helperForLemma_7_11_isOpen_measurableSet_generateFrom_openBoxes
  | solve | apply _root_.helperForLemma_7_11_isOpen_measurableSet_generateFrom_openBoxes <;> assumption

#print axioms recovered_11

lemma recovered_12
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hbox : ∀ a b : Fin m → ℝ,
      MeasureTheory.NullMeasurableSet
        (Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, a i < x i ∧ x i < b i}))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ V : Set (EuclideanSpace ℝ (Fin m)),
      @MeasurableSet (EuclideanSpace ℝ (Fin m))
        (MeasurableSpace.generateFrom
          {B : Set (EuclideanSpace ℝ (Fin m)) |
            ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
              ∀ i : Fin m, a i < x i ∧ x i < b i}}) V →
        MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' V))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  first
  | exact _root_.helperForLemma_7_11_nullMeasurable_preimage_of_generateFrom
  | solve | apply _root_.helperForLemma_7_11_nullMeasurable_preimage_of_generateFrom <;> assumption

#print axioms recovered_12

theorem recovered_13
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) →
      (IsLebesgueMeasurableFunction n m Ω f ↔
        ∀ a b : Fin m → ℝ,
          MeasureTheory.NullMeasurableSet
            (Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
              ∀ i : Fin m, a i < x i ∧ x i < b i}))
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  first
  | exact _root_.isLebesgueMeasurableFunction_iff_preimage_openBox_nullMeasurable
  | solve | apply _root_.isLebesgueMeasurableFunction_iff_preimage_openBox_nullMeasurable <;> assumption

#print axioms recovered_13
end Section05
end Chap07



end Recovery_F_7933d017614966d17595dc7d
