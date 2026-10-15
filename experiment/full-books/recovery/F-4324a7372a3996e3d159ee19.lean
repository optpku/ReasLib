import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4324a7372a3996e3d159ee19



section Chap01
section Section05

/-  Definition 1.21: A subset `X ⊆ ℝ` is sequentially compact if every sequence in `X` has a
convergent subsequence whose limit belongs to `X`. -/

abbrev recovered_0 (X : Set ℝ) : Prop :=
  IsSeqCompact X

/-  The book's sequential compactness is the same as `IsSeqCompact`. -/

example : @recovered_0 = @_root_.IsSequentiallyCompact := rfl
#print axioms recovered_0

lemma recovered_1 (X : Set ℝ) :
    IsSequentiallyCompact X ↔ IsSeqCompact X := by
  first
  | exact _root_.isSequentiallyCompact_iff_isSeqCompact
  | solve | apply _root_.isSequentiallyCompact_iff_isSeqCompact <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : Set ℝ) :
    (IsClosed X ∧ Bornology.IsBounded X) ↔ IsSequentiallyCompact X := by
  first
  | exact _root_.heineBorel_real_iff_isSequentiallyCompact
  | solve | apply _root_.heineBorel_real_iff_isSequentiallyCompact <;> assumption

#print axioms recovered_2

abbrev recovered_3 (X : Type*) [MetricSpace X] : Prop :=
  SeqCompactSpace X

/-  Book's compactness of a metric space, expressed as sequential compactness. -/

example : @recovered_3 = @_root_.IsSequentiallyCompactSpace := rfl
#print axioms recovered_3

abbrev recovered_4 (X : Type*) [MetricSpace X] : Prop :=
  IsSequentiallyCompactSpace (X:=X)

/-  The book's compactness of a metric space is equivalent to `SeqCompactSpace`. -/

example : @recovered_4 = @_root_.IsCompactSpace := rfl
#print axioms recovered_4

lemma recovered_5 (X : Type*) [MetricSpace X] :
    IsCompactSpace X ↔ SeqCompactSpace X := by
  first
  | exact _root_.isCompactSpace_iff_seqCompactSpace
  | solve | apply _root_.isCompactSpace_iff_seqCompactSpace <;> assumption

#print axioms recovered_5

abbrev recovered_6 {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  IsSeqCompact Y

/-  The book's compact subset notion is equivalent to `IsSeqCompact`. -/

example : @recovered_6 = @_root_.IsCompactSubset := rfl
#print axioms recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X] (Y : Set X) :
    IsCompactSubset (X:=X) Y ↔ IsSeqCompact Y := by
  first
  | exact _root_.isCompactSubset_iff_isSeqCompact
  | solve | apply _root_.isCompactSubset_iff_isSeqCompact <;> assumption

#print axioms recovered_7

def recovered_8 {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  Y = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ Y ⊆ Metric.ball x r

/-  The book's boundedness for subsets agrees with `Bornology.IsBounded`. -/

example : @recovered_8 = @_root_.IsBoundedSubset := rfl
#print axioms recovered_8

lemma recovered_9 {X : Type*} [MetricSpace X] (Y : Set X) :
    IsBoundedSubset (X:=X) Y ↔ Bornology.IsBounded Y := by
  first
  | exact _root_.isBoundedSubset_iff_isBounded
  | solve | apply _root_.isBoundedSubset_iff_isBounded <;> assumption

#print axioms recovered_9

abbrev recovered_10 (X : Type*) [MetricSpace X] : Prop :=
  BoundedSpace X

/-  The book's boundedness of a metric space matches `BoundedSpace`. -/

example : @recovered_10 = @_root_.IsBoundedSpace := rfl
#print axioms recovered_10

lemma recovered_11 (X : Type*) [MetricSpace X] :
    IsBoundedSpace X ↔ BoundedSpace X := by
  first
  | exact _root_.isBoundedSpace_iff_boundedSpace
  | solve | apply _root_.isBoundedSpace_iff_boundedSpace <;> assumption

#print axioms recovered_11

lemma recovered_12 (X : Type*) [MetricSpace X] :
    IsBoundedSpace X ↔ IsBoundedSubset (X:=X) (Set.univ : Set X) := by
  first
  | exact _root_.isBoundedSpace_iff_isBounded_univ
  | solve | apply _root_.isBoundedSpace_iff_isBounded_univ <;> assumption

#print axioms recovered_12

abbrev recovered_13 {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  IsCompact K

/-  The book's open-cover compactness for subsets agrees with `IsCompact`. -/

example : @recovered_13 = @_root_.IsCompactOpenCover := rfl
#print axioms recovered_13

lemma recovered_14 {X : Type*} [MetricSpace X] (K : Set X) :
    IsCompactOpenCover (X:=X) K ↔ IsCompact K := by
  first
  | exact _root_.isCompactOpenCover_iff_isCompact
  | solve | apply _root_.isCompactOpenCover_iff_isCompact <;> assumption

#print axioms recovered_14

abbrev recovered_15 (Y : Type*) [TopologicalSpace Y] : Prop :=
  CompactSpace Y

/-  The book's open-cover compactness for a space agrees with `CompactSpace`. -/

example : @recovered_15 = @_root_.IsCompactOpenCoverSpace := rfl
#print axioms recovered_15

lemma recovered_16 (Y : Type*) [TopologicalSpace Y] :
    IsCompactOpenCoverSpace Y ↔ CompactSpace Y := by
  first
  | exact _root_.isCompactOpenCoverSpace_iff_compactSpace
  | solve | apply _root_.isCompactOpenCoverSpace_iff_compactSpace <;> assumption

#print axioms recovered_16

abbrev recovered_17 (X : Type*) [MetricSpace X] : Prop :=
  TotallyBounded (Set.univ : Set X)

/-  The book's totally boundedness is equivalent to a finite cover by metric balls. -/

example : @recovered_17 = @_root_.IsTotallyBoundedSpace := rfl
#print axioms recovered_17

lemma recovered_18 (X : Type*) [MetricSpace X] :
    IsTotallyBoundedSpace X ↔
      ∀ ε > 0, ∃ t : Set X, t.Finite ∧
        (Set.univ : Set X) ⊆ ⋃ x ∈ t, Metric.ball x ε := by
  first
  | exact _root_.isTotallyBoundedSpace_iff_ball_cover
  | solve | apply _root_.isTotallyBoundedSpace_iff_ball_cover <;> assumption

#print axioms recovered_18

lemma recovered_19 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompactSpace X := by
  first
  | exact _root_.helperForProposition_1_28_compactSpace_of_isCompactSpace
  | solve | apply _root_.helperForProposition_1_28_compactSpace_of_isCompactSpace <;> assumption

#print axioms recovered_19

lemma recovered_20 (X : Type*) [MetricSpace X]
    [CompactSpace X] : CompleteSpace X := by
  first
  | exact _root_.helperForProposition_1_28_completeSpace_of_compactSpace
  | solve | apply _root_.helperForProposition_1_28_completeSpace_of_compactSpace <;> assumption

#print axioms recovered_20

lemma recovered_21 (X : Type*) [MetricSpace X]
    [CompactSpace X] : BoundedSpace X := by
  first
  | exact _root_.helperForProposition_1_28_boundedSpace_of_compactSpace
  | solve | apply _root_.helperForProposition_1_28_boundedSpace_of_compactSpace <;> assumption

#print axioms recovered_21

theorem recovered_22 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompleteSpace X ∧ IsBoundedSpace X := by
  first
  | exact _root_.compactSpace_complete_and_bounded_prop
  | solve | apply _root_.compactSpace_complete_and_bounded_prop <;> assumption

#print axioms recovered_22

theorem recovered_23 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompleteSpace X ∧ IsBoundedSpace X := by
  first
  | exact _root_.compactSpace_complete_and_bounded
  | solve | apply _root_.compactSpace_complete_and_bounded <;> assumption

#print axioms recovered_23

lemma recovered_24 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y := by
  first
  | exact _root_.helperForTheorem_1_6_isClosed
  | solve | apply _root_.helperForTheorem_1_6_isClosed <;> assumption

#print axioms recovered_24

theorem recovered_25 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y ∧ IsBoundedSubset (X := X) Y := by
  first
  | exact _root_.compactSubset_closed_and_bounded_prop
  | solve | apply _root_.compactSubset_closed_and_bounded_prop <;> assumption

#print axioms recovered_25

theorem recovered_26 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y ∧ IsBoundedSubset (X := X) Y := by
  first
  | exact _root_.compactSubset_closed_and_bounded
  | solve | apply _root_.compactSubset_closed_and_bounded <;> assumption

#print axioms recovered_26

theorem recovered_27 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E := by
  first
  | exact _root_.heineBorel_Rn_iff_isClosed_isBounded_prop
  | solve | apply _root_.heineBorel_Rn_iff_isClosed_isBounded_prop <;> assumption

#print axioms recovered_27

theorem recovered_28 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E := by
  first
  | exact _root_.heineBorel_Rn_iff_isClosed_isBounded
  | solve | apply _root_.heineBorel_Rn_iff_isClosed_isBounded <;> assumption

#print axioms recovered_28

lemma recovered_29 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsCompact Y := by
  first
  | exact _root_.helperForTheorem_1_8_isCompact
  | solve | apply _root_.helperForTheorem_1_8_isCompact <;> assumption

#print axioms recovered_29

theorem recovered_30 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) {A : Type*} (V : A → Set X)
    (hV : ∀ α, IsOpen (V α)) (hcover : Y ⊆ ⋃ α, V α) :
    ∃ F : Finset A, Y ⊆ ⋃ α ∈ F, V α := by
  first
  | exact _root_.compactSubset_finite_subcover
  | solve | apply _root_.compactSubset_finite_subcover <;> assumption

#print axioms recovered_30

lemma recovered_31 (Y : Type u) [TopologicalSpace Y]
    (hcover :
      ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
        (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) :
    IsCompact (Set.univ : Set Y) := by
  first
  | exact _root_.helperForTheorem_1_9_isCompact_univ_of_openCover
  | solve | apply _root_.helperForTheorem_1_9_isCompact_univ_of_openCover <;> assumption

#print axioms recovered_31

theorem recovered_32 (Y : Type u) [TopologicalSpace Y]
    (hcover :
      ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
        (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) :
    CompactSpace Y := by
  first
  | exact _root_.heineBorelProperty_implies_compactSpace
  | solve | apply _root_.heineBorelProperty_implies_compactSpace <;> assumption

#print axioms recovered_32

theorem recovered_33 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K n).Nonempty := by
  first
  | exact _root_.nested_compact_inter_nonempty
  | solve | apply _root_.nested_compact_inter_nonempty <;> assumption

#print axioms recovered_33

theorem recovered_34 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K (n + 1)).Nonempty := by
  first
  | exact _root_.nested_compact_inter_nonempty_from_one_prop
  | solve | apply _root_.nested_compact_inter_nonempty_from_one_prop <;> assumption

#print axioms recovered_34

theorem recovered_35 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K (n + 1)).Nonempty := by
  first
  | exact _root_.nested_compact_inter_nonempty_from_one
  | solve | apply _root_.nested_compact_inter_nonempty_from_one <;> assumption

#print axioms recovered_35

lemma recovered_36 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompact Y) : IsCompact (Set.univ : Set Y) := by
  first
  | exact _root_.helperForTheorem_1_12_isCompact_univ_subtype
  | solve | apply _root_.helperForTheorem_1_12_isCompact_univ_subtype <;> assumption

#print axioms recovered_36

theorem recovered_37 (X : Type*) [MetricSpace X] :
    (∀ (Y : Set X), IsCompact Y → ∀ (Z : Set Y), IsCompact Z ↔ IsClosed Z) ∧
      (∀ {ι : Type*} (s : Finset ι) (Y : ι → Set X),
        (∀ i ∈ s, IsCompact (Y i)) → IsCompact (⋃ i ∈ s, Y i)) ∧
      (∀ {Z : Set X}, Z.Finite → IsCompact Z) := by
  first
  | exact _root_.compact_basic_properties
  | solve | apply _root_.compact_basic_properties <;> assumption

#print axioms recovered_37

theorem recovered_38 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompact Y) (Z : Set Y) :
    IsCompact Z ↔ IsClosed Z := by
  first
  | exact _root_.compact_subset_iff_closed_in_compact
  | solve | apply _root_.compact_subset_iff_closed_in_compact <;> assumption

#print axioms recovered_38

theorem recovered_39 {X : Type*} [MetricSpace X] {ι : Type*} (s : Finset ι)
    (Y : ι → Set X) (hY : ∀ i ∈ s, IsCompact (Y i)) :
    IsCompact (⋃ i ∈ s, Y i) := by
  first
  | exact _root_.compact_iUnion_finset
  | solve | apply _root_.compact_iUnion_finset <;> assumption

#print axioms recovered_39

theorem recovered_40 {X : Type*} [MetricSpace X] {Z : Set X} (hZ : Z.Finite) :
    IsCompact Z := by
  first
  | exact _root_.finite_isCompact
  | solve | apply _root_.finite_isCompact <;> assumption

#print axioms recovered_40

theorem recovered_41 (X : Type*) [MetricSpace X] :
    IsSequentiallyCompactSpace X ↔ IsCompactOpenCoverSpace X := by
  first
  | exact _root_.sequentiallyCompactSpace_iff_compactOpenCoverSpace_prop
  | solve | apply _root_.sequentiallyCompactSpace_iff_compactOpenCoverSpace_prop <;> assumption

#print axioms recovered_41

theorem recovered_42 (X : Type*) [MetricSpace X] :
    IsSequentiallyCompactSpace X ↔ IsCompactOpenCoverSpace X := by
  first
  | exact _root_.sequentiallyCompactSpace_iff_compactOpenCoverSpace
  | solve | apply _root_.sequentiallyCompactSpace_iff_compactOpenCoverSpace <;> assumption

#print axioms recovered_42

def recovered_43 (m n : ℤ) : ℝ :=
  if m = n then 0 else 1

/-  Helper for Proposition 1.29: the discrete distance on `ℤ` is zero on the diagonal. -/

example : @recovered_43 = @_root_.intDiscreteDist := rfl
#print axioms recovered_43

lemma recovered_44 (m : ℤ) : intDiscreteDist m m = 0 := by
  first
  | exact _root_.intDiscreteDist_self
  | solve | apply _root_.intDiscreteDist_self <;> assumption

#print axioms recovered_44

lemma recovered_45 (m n : ℤ) : intDiscreteDist m n = intDiscreteDist n m := by
  first
  | exact _root_.intDiscreteDist_comm
  | solve | apply _root_.intDiscreteDist_comm <;> assumption

#print axioms recovered_45

lemma recovered_46 (m n k : ℤ) :
    intDiscreteDist m k ≤ intDiscreteDist m n + intDiscreteDist n k := by
  first
  | exact _root_.intDiscreteDist_triangle
  | solve | apply _root_.intDiscreteDist_triangle <;> assumption

#print axioms recovered_46

lemma recovered_47 {m n : ℤ} :
    intDiscreteDist m n = 0 → m = n := by
  first
  | exact _root_.intDiscreteDist_eq_of_dist_eq_zero
  | solve | apply _root_.intDiscreteDist_eq_of_dist_eq_zero <;> assumption

#print axioms recovered_47

def recovered_48 : MetricSpace ℤ :=
  { dist := intDiscreteDist
    dist_self := intDiscreteDist_self
    dist_comm := intDiscreteDist_comm
    dist_triangle := intDiscreteDist_triangle
    eq_of_dist_eq_zero := intDiscreteDist_eq_of_dist_eq_zero }


example : @recovered_48 = @_root_.intDiscreteMetricSpace := rfl
#print axioms recovered_48
section IntDiscreteMetricInstances


local instance : MetricSpace ℤ := intDiscreteMetricSpace

local instance : Dist ℤ := ⟨intDiscreteDist⟩

local instance : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace

local instance : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace

local instance : TopologicalSpace ℤ :=
  intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance : Bornology ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toBornology

/-  Helper for Proposition 1.29: in the discrete metric on `ℤ`, distance < 1/2 forces equality. -/

lemma recovered_55 {m n : ℤ} :
    intDiscreteDist m n < (1 / 2 : ℝ) → m = n := by
  first
  | exact _root_.helperForProposition_1_29_eq_of_dist_lt_one_half
  | solve | apply _root_.helperForProposition_1_29_eq_of_dist_lt_one_half <;> assumption

#print axioms recovered_55

lemma recovered_56 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    DiscreteTopology ℤ := by
  first
  | exact _root_.helperForProposition_1_29_discreteTopology_intDiscrete
  | solve | apply _root_.helperForProposition_1_29_discreteTopology_intDiscrete <;> assumption

#print axioms recovered_56

lemma recovered_57 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    CompleteSpace ℤ := by
  first
  | exact _root_.helperForProposition_1_29_completeSpace_intDiscrete
  | solve | apply _root_.helperForProposition_1_29_completeSpace_intDiscrete <;> assumption

#print axioms recovered_57

lemma recovered_58 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : Bornology ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toBornology
    BoundedSpace ℤ := by
  first
  | exact _root_.helperForProposition_1_29_boundedSpace_intDiscrete
  | solve | apply _root_.helperForProposition_1_29_boundedSpace_intDiscrete <;> assumption

#print axioms recovered_58

lemma recovered_59 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ¬ CompactSpace ℤ := by
  first
  | exact _root_.helperForProposition_1_29_not_compactSpace_intDiscrete
  | solve | apply _root_.helperForProposition_1_29_not_compactSpace_intDiscrete <;> assumption

#print axioms recovered_59

theorem recovered_60 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    CompleteSpace ℤ ∧ BoundedSpace ℤ ∧ ¬ CompactSpace ℤ := by
  first
  | exact _root_.int_discreteMetric_complete_bounded_not_compact
  | solve | apply _root_.int_discreteMetric_complete_bounded_not_compact <;> assumption

#print axioms recovered_60
end IntDiscreteMetricInstances

/-  Helper for Proposition 1.36: every integer lies in the ball of radius `2` around `0`. -/

lemma recovered_61 (z : ℤ) :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
    z ∈ Metric.ball (0 : ℤ) 2 := by
  first
  | exact _root_.helperForProposition_1_36_mem_ball_zero_two_intDiscrete
  | solve | apply _root_.helperForProposition_1_36_mem_ball_zero_two_intDiscrete <;> assumption

#print axioms recovered_61

lemma recovered_62 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
    IsBoundedSubset (X:=ℤ) (Set.univ : Set ℤ) := by
  first
  | exact _root_.helperForProposition_1_36_isBoundedSubset_univ_intDiscrete
  | solve | apply _root_.helperForProposition_1_36_isBoundedSubset_univ_intDiscrete <;> assumption

#print axioms recovered_62

lemma recovered_63 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ¬ IsCompact (Set.univ : Set ℤ) := by
  first
  | exact _root_.helperForProposition_1_36_not_isCompact_univ_intDiscrete
  | solve | apply _root_.helperForProposition_1_36_not_isCompact_univ_intDiscrete <;> assumption

#print axioms recovered_63

theorem recovered_64 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    IsClosed (Set.univ : Set ℤ) ∧ IsBoundedSubset (X:=ℤ) (Set.univ) ∧
      ¬ IsCompactOpenCover (X:=ℤ) (Set.univ) := by
  first
  | exact _root_.int_discrete_closed_bounded_not_compact
  | solve | apply _root_.int_discrete_closed_bounded_not_compact <;> assumption

#print axioms recovered_64
end Section05
end Chap01



end Recovery_F_4324a7372a3996e3d159ee19
