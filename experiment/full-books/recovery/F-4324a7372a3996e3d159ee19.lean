import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section05
import ReasLib.Analysis.MetricSpace.Bounded
import ReasLib.Analysis.MetricSpace.Compact
import ReasLib.Analysis.MetricSpace.Discrete
import ReasLib.Topology.Compact.Basic
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4324a7372a3996e3d159ee19



section Chap01
section Section05

                                                                                            
                                                     

abbrev recovered_0 (X : Set ℝ) : Prop :=
  IsSeqCompact X

                                                                       

theorem recovered_owner_equation_0 (X : Set ℝ) : recovered_0 (X := X) = (_root_.IsSeqCompact X) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev IsSequentiallyCompact (X : Set ℝ) : Prop :=
  IsSeqCompact X

                                                                       

lemma recovered_1 (X : Set ℝ) :
    IsSequentiallyCompact X ↔ IsSeqCompact X := by
  rfl
#print axioms recovered_1
alias «isSequentiallyCompact_iff_isSeqCompact» := recovered_1

theorem recovered_2 (X : Set ℝ) :
    (IsClosed X ∧ Bornology.IsBounded X) ↔ IsSequentiallyCompact X := by
  have hcompact : IsCompact X ↔ IsClosed X ∧ Bornology.IsBounded X := by
    simpa using (Metric.isCompact_iff_isClosed_bounded (s := X))
  have hseq : IsCompact X ↔ IsSeqCompact X := by
    simpa using (UniformSpace.isCompact_iff_isSeqCompact (s := X))
  simpa [IsSequentiallyCompact] using hcompact.symm.trans hseq
#print axioms recovered_2
alias «heineBorel_real_iff_isSequentiallyCompact» := recovered_2

abbrev recovered_3 (X : Type*) [MetricSpace X] : Prop :=
  SeqCompactSpace X

                                                                                 

theorem recovered_owner_equation_3 (X : Type*) [MetricSpace X] : recovered_3 (X := X) = (_root_.SeqCompactSpace X) := by rfl
#print axioms recovered_owner_equation_3
#print axioms recovered_3
abbrev IsSequentiallyCompactSpace (X : Type*) [MetricSpace X] : Prop :=
  SeqCompactSpace X

                                                                                 

abbrev recovered_4 (X : Type*) [MetricSpace X] : Prop :=
  IsSequentiallyCompactSpace (X:=X)

                                                                                   

theorem recovered_owner_equation_4 (X : Type*) [MetricSpace X] : recovered_4 (X := X) = (_root_.SeqCompactSpace X) := by rfl
#print axioms recovered_owner_equation_4
#print axioms recovered_4
abbrev IsCompactSpace (X : Type*) [MetricSpace X] : Prop :=
  IsSequentiallyCompactSpace (X:=X)

                                                                                   

lemma recovered_5 (X : Type*) [MetricSpace X] :
    IsCompactSpace X ↔ SeqCompactSpace X := by
  rfl
#print axioms recovered_5
alias «isCompactSpace_iff_seqCompactSpace» := recovered_5

abbrev recovered_6 {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  IsSeqCompact Y

                                                                        

theorem recovered_owner_equation_6 {X : Type*} [MetricSpace X] (Y : Set X) : recovered_6 (X := X) (Y := Y) = (_root_.IsSeqCompact Y) := by rfl
#print axioms recovered_owner_equation_6
#print axioms recovered_6
abbrev IsCompactSubset {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  IsSeqCompact Y

                                                                        

lemma recovered_7 {X : Type*} [MetricSpace X] (Y : Set X) :
    IsCompactSubset (X:=X) Y ↔ IsSeqCompact Y := by
  rfl
#print axioms recovered_7
alias «isCompactSubset_iff_isSeqCompact» := recovered_7

def recovered_8 {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  Y = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ Y ⊆ Metric.ball x r

                                                                            

theorem recovered_owner_equation_8 {X : Type*} [MetricSpace X] (Y : Set X) : recovered_8 (X := X) (Y := Y) = (_root_.Bornology.IsBounded Y) := by
  apply propext
  classical
    constructor
    · intro h
      rcases h with hY | hY
      · subst hY
        simpa using (Bornology.isBounded_empty : Bornology.IsBounded (∅ : Set X))
      · rcases hY with ⟨x, r, _, hsub⟩
        exact (Metric.isBounded_ball (x := x) (r := r)).subset hsub
    · intro h
      by_cases hY : Y = ∅
      · exact Or.inl hY
      · have hne : Y.Nonempty := Set.nonempty_iff_ne_empty.2 hY
        rcases hne with ⟨x, hx⟩
        rcases (h.subset_ball_lt 0 x) with ⟨r, hrpos, hsub⟩
        have hr0 : 0 ≤ r := le_of_lt hrpos
        exact Or.inr ⟨x, r, hr0, hsub⟩

  /-  A metric space is bounded if it is a `BoundedSpace`. -/
#print axioms recovered_owner_equation_8
#print axioms recovered_8
abbrev IsBoundedSubset {X : Type*} [MetricSpace X] (Y : Set X) : Prop :=
  Y = ∅ ∨ ∃ x : X, ∃ r : ℝ, 0 ≤ r ∧ Y ⊆ Metric.ball x r

                                                                            

lemma recovered_9 {X : Type*} [MetricSpace X] (Y : Set X) :
    IsBoundedSubset (X:=X) Y ↔ Bornology.IsBounded Y := by
  first
  | exact _root_.Metric.empty_or_subset_ball_iff_isBounded
  | exact _root_.Metric.empty_or_subset_ball_iff_isBounded (X := X) (Y := Y)
  | solve | apply _root_.Metric.empty_or_subset_ball_iff_isBounded <;> assumption
  | solve | symm; apply _root_.Metric.empty_or_subset_ball_iff_isBounded <;> assumption

#print axioms recovered_9
alias «isBoundedSubset_iff_isBounded» := recovered_9

abbrev recovered_10 (X : Type*) [MetricSpace X] : Prop :=
  BoundedSpace X

                                                                       

theorem recovered_owner_equation_10 (X : Type*) [MetricSpace X] : recovered_10 (X := X) = (_root_.BoundedSpace X) := by rfl
#print axioms recovered_owner_equation_10
#print axioms recovered_10
abbrev IsBoundedSpace (X : Type*) [MetricSpace X] : Prop :=
  BoundedSpace X

                                                                       

lemma recovered_11 (X : Type*) [MetricSpace X] :
    IsBoundedSpace X ↔ BoundedSpace X := Iff.rfl
#print axioms recovered_11
alias «isBoundedSpace_iff_boundedSpace» := recovered_11

lemma recovered_12 (X : Type*) [MetricSpace X] :
    IsBoundedSpace X ↔ IsBoundedSubset (X:=X) (Set.univ : Set X) := by
  classical
  calc
    IsBoundedSpace X ↔ BoundedSpace X := Iff.rfl
    _ ↔ Bornology.IsBounded (Set.univ : Set X) :=
      (Bornology.isBounded_univ (α := X)).symm
    _ ↔ IsBoundedSubset (X:=X) (Set.univ : Set X) :=
      (isBoundedSubset_iff_isBounded (X := X) (Y := Set.univ)).symm
#print axioms recovered_12
alias «isBoundedSpace_iff_isBounded_univ» := recovered_12

abbrev recovered_13 {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  IsCompact K

                                                                             

theorem recovered_owner_equation_13 {X : Type*} [MetricSpace X] (K : Set X) : recovered_13 (X := X) (K := K) = (_root_.IsCompact K) := by rfl
#print axioms recovered_owner_equation_13
#print axioms recovered_13
abbrev IsCompactOpenCover {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  IsCompact K

                                                                             

lemma recovered_14 {X : Type*} [MetricSpace X] (K : Set X) :
    IsCompactOpenCover (X:=X) K ↔ IsCompact K := Iff.rfl
#print axioms recovered_14
alias «isCompactOpenCover_iff_isCompact» := recovered_14

abbrev recovered_15 (Y : Type*) [TopologicalSpace Y] : Prop :=
  CompactSpace Y

                                                                                

theorem recovered_owner_equation_15 (Y : Type*) [TopologicalSpace Y] : recovered_15 (Y := Y) = (_root_.CompactSpace Y) := by rfl
#print axioms recovered_owner_equation_15
#print axioms recovered_15
abbrev IsCompactOpenCoverSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  CompactSpace Y

                                                                                

lemma recovered_16 (Y : Type*) [TopologicalSpace Y] :
    IsCompactOpenCoverSpace Y ↔ CompactSpace Y := Iff.rfl
#print axioms recovered_16
alias «isCompactOpenCoverSpace_iff_compactSpace» := recovered_16

abbrev recovered_17 (X : Type*) [MetricSpace X] : Prop :=
  TotallyBounded (Set.univ : Set X)

                                                                                      

theorem recovered_owner_equation_17 (X : Type*) [MetricSpace X] : recovered_17 (X := X) = (_root_.TotallyBounded (Set.univ : Set X)) := by rfl
#print axioms recovered_owner_equation_17
#print axioms recovered_17
abbrev IsTotallyBoundedSpace (X : Type*) [MetricSpace X] : Prop :=
  TotallyBounded (Set.univ : Set X)

                                                                                      

lemma recovered_18 (X : Type*) [MetricSpace X] :
    IsTotallyBoundedSpace X ↔
      ∀ ε > 0, ∃ t : Set X, t.Finite ∧
        (Set.univ : Set X) ⊆ ⋃ x ∈ t, Metric.ball x ε := by
  simpa [IsTotallyBoundedSpace] using
    (Metric.totallyBounded_iff (s := (Set.univ : Set X)))
#print axioms recovered_18
alias «isTotallyBoundedSpace_iff_ball_cover» := recovered_18

lemma recovered_19 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompactSpace X := by
  have hseq : SeqCompactSpace X := hX
  exact (UniformSpace.compactSpace_iff_seqCompactSpace (X := X)).2 hseq
#print axioms recovered_19
alias «helperForProposition_1_28_compactSpace_of_isCompactSpace» := recovered_19

lemma recovered_20 (X : Type*) [MetricSpace X]
    [CompactSpace X] : CompleteSpace X := by
  infer_instance

#print axioms recovered_20
alias «helperForProposition_1_28_completeSpace_of_compactSpace» := recovered_20

lemma recovered_21 (X : Type*) [MetricSpace X]
    [CompactSpace X] : BoundedSpace X := by
  have hcompact : IsCompact (Set.univ : Set X) := isCompact_univ
  have hbounded : Bornology.IsBounded (Set.univ : Set X) := by
    simpa using hcompact.isBounded
  exact (Bornology.isBounded_univ (α := X)).1 hbounded
#print axioms recovered_21
alias «helperForProposition_1_28_boundedSpace_of_compactSpace» := recovered_21

theorem recovered_22 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompleteSpace X ∧ IsBoundedSpace X := by
  haveI : CompactSpace X :=
    helperForProposition_1_28_compactSpace_of_isCompactSpace (X := X) hX
  constructor
  · exact helperForProposition_1_28_completeSpace_of_compactSpace (X := X)
  · exact helperForProposition_1_28_boundedSpace_of_compactSpace (X := X)
#print axioms recovered_22
alias «compactSpace_complete_and_bounded_prop» := recovered_22

theorem recovered_23 (X : Type*) [MetricSpace X]
    (hX : IsCompactSpace X) : CompleteSpace X ∧ IsBoundedSpace X := by
  simpa using compactSpace_complete_and_bounded_prop (X := X) hX
#print axioms recovered_23
alias «compactSpace_complete_and_bounded» := recovered_23

lemma recovered_24 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y := by
  have hcompact : IsCompact Y := by
    have hseq : IsCompact Y ↔ IsSeqCompact Y := by
      simpa using (UniformSpace.isCompact_iff_isSeqCompact (s := Y))
    exact hseq.mpr hY
  exact hcompact.isClosed
#print axioms recovered_24
alias «helperForTheorem_1_6_isClosed» := recovered_24

theorem recovered_25 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y ∧ IsBoundedSubset (X := X) Y := by
  constructor
  · exact helperForTheorem_1_6_isClosed (X := X) (Y := Y) hY
  ·
    have hcompact : IsCompact Y := by
      have hseq : IsCompact Y ↔ IsSeqCompact Y := by
        simpa using (UniformSpace.isCompact_iff_isSeqCompact (s := Y))
      exact hseq.mpr hY
    have hbounded : Bornology.IsBounded Y := hcompact.isBounded
    exact (isBoundedSubset_iff_isBounded (X := X) (Y := Y)).2 hbounded
#print axioms recovered_25
alias «compactSubset_closed_and_bounded_prop» := recovered_25

theorem recovered_26 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsClosed Y ∧ IsBoundedSubset (X := X) Y := by
  simpa using compactSubset_closed_and_bounded_prop (X := X) (Y := Y) hY
#print axioms recovered_26
alias «compactSubset_closed_and_bounded» := recovered_26

theorem recovered_27 (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E := by
  first
  | exact _root_.Metric.isCompact_iff_isClosed_bounded
  | exact _root_.Metric.isCompact_iff_isClosed_bounded (n := n) (E := E)
  | solve | apply _root_.Metric.isCompact_iff_isClosed_bounded <;> assumption
  | solve | symm; apply _root_.Metric.isCompact_iff_isClosed_bounded <;> assumption

#print axioms recovered_27
alias «heineBorel_Rn_iff_isClosed_isBounded_prop» := recovered_27

theorem recovered_28 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact E ↔ IsClosed E ∧ Bornology.IsBounded E := by
  simpa using heineBorel_Rn_iff_isClosed_isBounded_prop n E
#print axioms recovered_28
alias «heineBorel_Rn_iff_isClosed_isBounded» := recovered_28

lemma recovered_29 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) : IsCompact Y := by
  have hseq : IsCompact Y ↔ IsSeqCompact Y := by
    simpa using (UniformSpace.isCompact_iff_isSeqCompact (s := Y))
  exact hseq.mpr hY
#print axioms recovered_29
alias «helperForTheorem_1_8_isCompact» := recovered_29

theorem recovered_30 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompactSubset (X := X) Y) {A : Type*} (V : A → Set X)
    (hV : ∀ α, IsOpen (V α)) (hcover : Y ⊆ ⋃ α, V α) :
    ∃ F : Finset A, Y ⊆ ⋃ α ∈ F, V α := by
  have hcompact : IsCompact Y :=
    helperForTheorem_1_8_isCompact (X := X) (Y := Y) hY
  simpa using IsCompact.elim_finite_subcover hcompact V hV hcover
#print axioms recovered_30
alias «compactSubset_finite_subcover» := recovered_30

lemma recovered_31 (Y : Type u) [TopologicalSpace Y]
    (hcover :
      ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
        (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) :
    IsCompact (Set.univ : Set Y) := by
  refine isCompact_of_finite_subcover (s := (Set.univ : Set Y)) ?_
  intro ι U hUopen hUcover
  exact hcover U hUopen hUcover

#print axioms recovered_31
alias «helperForTheorem_1_9_isCompact_univ_of_openCover» := recovered_31

theorem recovered_32 (Y : Type u) [TopologicalSpace Y]
    (hcover :
      ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
        (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) :
    CompactSpace Y := by
  first
  | exact _root_.compactSpace_of_finite_subcover
  | exact _root_.compactSpace_of_finite_subcover (Y := Y) (hcover := hcover)
  | solve | apply _root_.compactSpace_of_finite_subcover <;> assumption
  | solve | symm; apply _root_.compactSpace_of_finite_subcover <;> assumption

#print axioms recovered_32
alias «heineBorelProperty_implies_compactSpace» := recovered_32

theorem recovered_33 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K n).Nonempty := by
  first
  | exact _root_.IsCompact.nonempty_iInter_of_sequence_nonempty
  | exact _root_.IsCompact.nonempty_iInter_of_sequence_nonempty (X := X) (K := K) (hKcompact := hKcompact) (hKnonempty := hKnonempty) (hmono := hmono)
  | solve | apply _root_.IsCompact.nonempty_iInter_of_sequence_nonempty <;> assumption
  | solve | symm; apply _root_.IsCompact.nonempty_iInter_of_sequence_nonempty <;> assumption

#print axioms recovered_33
alias «nested_compact_inter_nonempty» := recovered_33

theorem recovered_34 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K (n + 1)).Nonempty := by
  simpa using
    (nested_compact_inter_nonempty (K := fun n => K (n + 1))
      (hKcompact := fun n => hKcompact (n + 1))
      (hKnonempty := fun n => hKnonempty (n + 1))
      (hmono := fun n => hmono (n + 1)))

/-  A nested sequence of nonempty compact subsets has nonempty intersection starting at `n = 1`. -/
#print axioms recovered_34
alias «nested_compact_inter_nonempty_from_one_prop» := recovered_34

theorem recovered_35 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hKcompact : ∀ n, IsCompact (K n)) (hKnonempty : ∀ n, (K n).Nonempty)
    (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K (n + 1)).Nonempty := by exact nested_compact_inter_nonempty_from_one_prop (K := K) hKcompact hKnonempty hmono

/-  Helper for Theorem 1.12: compactness of `univ` in the subtype of a compact set. -/
#print axioms recovered_35
alias «nested_compact_inter_nonempty_from_one» := recovered_35

lemma recovered_36 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompact Y) : IsCompact (Set.univ : Set Y) := by
  have himage : IsCompact ((Subtype.val) '' (Set.univ : Set Y) : Set X) := by
    simpa [Set.image_univ, Subtype.range_coe] using hY
  exact (Subtype.isCompact_iff).2 himage
#print axioms recovered_36
alias «helperForTheorem_1_12_isCompact_univ_subtype» := recovered_36

theorem recovered_37 (X : Type*) [MetricSpace X] :
    (∀ (Y : Set X), IsCompact Y → ∀ (Z : Set Y), IsCompact Z ↔ IsClosed Z) ∧
      (∀ {ι : Type*} (s : Finset ι) (Y : ι → Set X),
        (∀ i ∈ s, IsCompact (Y i)) → IsCompact (⋃ i ∈ s, Y i)) ∧
      (∀ {Z : Set X}, Z.Finite → IsCompact Z) := by
  first
  | exact _root_.compact_basic_properties
  | exact _root_.compact_basic_properties (X := X)
  | solve | apply _root_.compact_basic_properties <;> assumption
  | solve | symm; apply _root_.compact_basic_properties <;> assumption

#print axioms recovered_37
alias «compact_basic_properties» := recovered_37

theorem recovered_38 {X : Type*} [MetricSpace X] {Y : Set X}
    (hY : IsCompact Y) (Z : Set Y) :
    IsCompact Z ↔ IsClosed Z := by
  first
  | exact _root_.IsCompact.isCompact_iff_isClosed_subtype
  | exact _root_.IsCompact.isCompact_iff_isClosed_subtype (X := X) (Y := Y) (hY := hY) (Z := Z)
  | solve | apply _root_.IsCompact.isCompact_iff_isClosed_subtype <;> assumption
  | solve | symm; apply _root_.IsCompact.isCompact_iff_isClosed_subtype <;> assumption

#print axioms recovered_38
alias «compact_subset_iff_closed_in_compact» := recovered_38

theorem recovered_39 {X : Type*} [MetricSpace X] {ι : Type*} (s : Finset ι)
    (Y : ι → Set X) (hY : ∀ i ∈ s, IsCompact (Y i)) :
    IsCompact (⋃ i ∈ s, Y i) := by
  first
  | exact _root_.Finset.isCompact_biUnion
  | exact _root_.Finset.isCompact_biUnion (X := X) (ι := ι) (s := s) (Y := Y) (hY := hY)
  | solve | apply _root_.Finset.isCompact_biUnion <;> assumption
  | solve | symm; apply _root_.Finset.isCompact_biUnion <;> assumption

#print axioms recovered_39
alias «compact_iUnion_finset» := recovered_39

theorem recovered_40 {X : Type*} [MetricSpace X] {Z : Set X} (hZ : Z.Finite) :
    IsCompact Z := by
  first
  | exact _root_.Set.Finite.isCompact
  | exact _root_.Set.Finite.isCompact (X := X) (Z := Z) (hZ := hZ)
  | solve | apply _root_.Set.Finite.isCompact <;> assumption
  | solve | symm; apply _root_.Set.Finite.isCompact <;> assumption

#print axioms recovered_40
alias «finite_isCompact» := recovered_40

theorem recovered_41 (X : Type*) [MetricSpace X] :
    IsSequentiallyCompactSpace X ↔ IsCompactOpenCoverSpace X := by
  simpa [IsSequentiallyCompactSpace, IsCompactOpenCoverSpace] using
    (UniformSpace.compactSpace_iff_seqCompactSpace (X := X)).symm
#print axioms recovered_41
alias «sequentiallyCompactSpace_iff_compactOpenCoverSpace_prop» := recovered_41

theorem recovered_42 (X : Type*) [MetricSpace X] :
    IsSequentiallyCompactSpace X ↔ IsCompactOpenCoverSpace X := by
  simpa using sequentiallyCompactSpace_iff_compactOpenCoverSpace_prop (X := X)
#print axioms recovered_42
alias «sequentiallyCompactSpace_iff_compactOpenCoverSpace» := recovered_42

def recovered_43 (m n : ℤ) : ℝ :=
  if m = n then 0 else 1

                                                                                         

theorem recovered_owner_equation_43 (m n : ℤ) : recovered_43 (m := m) (n := n) = (_root_.discreteMetric m n) := by
  classical
  by_cases h : m = n <;> simp [recovered_43, _root_.discreteMetric, h]
#print axioms recovered_owner_equation_43
#print axioms recovered_43
abbrev intDiscreteDist (m n : ℤ) : ℝ :=
  if m = n then 0 else 1

                                                                                         

lemma recovered_44 (m : ℤ) : intDiscreteDist m m = 0 := by
  simp [intDiscreteDist]
#print axioms recovered_44
alias «intDiscreteDist_self» := recovered_44

lemma recovered_45 (m n : ℤ) : intDiscreteDist m n = intDiscreteDist n m := by
  by_cases h : m = n
  · subst h; simp [intDiscreteDist]
  · have h' : n ≠ m := by
      simpa [eq_comm] using h
    simp [intDiscreteDist, h, h']
#print axioms recovered_45
alias «intDiscreteDist_comm» := recovered_45

lemma recovered_46 (m n k : ℤ) :
    intDiscreteDist m k ≤ intDiscreteDist m n + intDiscreteDist n k := by
  by_cases hmn : m = n
  · by_cases hnk : n = k
    · subst hmn; subst hnk; simp [intDiscreteDist]
    · subst hmn; simp [intDiscreteDist, hnk]
  · by_cases hnk : n = k
    · subst hnk; simp [intDiscreteDist, hmn]
    · by_cases hmk : m = k
      · subst hmk; simp [intDiscreteDist, hmn, hnk]
      · simp [intDiscreteDist, hmn, hnk, hmk]
#print axioms recovered_46
alias «intDiscreteDist_triangle» := recovered_46

lemma recovered_47 {m n : ℤ} :
    intDiscreteDist m n = 0 → m = n := by
  intro hdist
  by_cases h : m = n
  · exact h
  · exfalso
    have hne : intDiscreteDist m n ≠ 0 := by
      simp [intDiscreteDist, h]
    exact hne hdist
#print axioms recovered_47
alias «intDiscreteDist_eq_of_dist_eq_zero» := recovered_47

def recovered_48 : MetricSpace ℤ :=
  { dist := intDiscreteDist
    dist_self := intDiscreteDist_self
    dist_comm := intDiscreteDist_comm
    dist_triangle := intDiscreteDist_triangle
    eq_of_dist_eq_zero := intDiscreteDist_eq_of_dist_eq_zero }


theorem recovered_owner_equation_48  : recovered_48  = (_root_.discreteMetricSpace ℤ) := by
  apply MetricSpace.ext
  apply Dist.ext
  funext x y
  exact recovered_owner_equation_43 x y
#print axioms recovered_owner_equation_48
#print axioms recovered_48
abbrev intDiscreteMetricSpace : MetricSpace ℤ :=
  { dist := intDiscreteDist
    dist_self := intDiscreteDist_self
    dist_comm := intDiscreteDist_comm
    dist_triangle := intDiscreteDist_triangle
    eq_of_dist_eq_zero := intDiscreteDist_eq_of_dist_eq_zero }

section IntDiscreteMetricInstances


local instance recovered_49 : MetricSpace ℤ := intDiscreteMetricSpace

theorem recovered_49_owner_equation : @recovered_49 = ((_root_.discreteMetricSpace ℤ)) := by exact recovered_owner_equation_48
#print axioms recovered_49_owner_equation
#print axioms recovered_49

local instance recovered_50 : Dist ℤ := ⟨intDiscreteDist⟩

theorem recovered_50_owner_equation : @recovered_50 = ((_root_.discreteMetricSpace ℤ).toPseudoMetricSpace.toDist) := by
  apply Dist.ext
  funext x y
  exact recovered_owner_equation_43 x y
#print axioms recovered_50_owner_equation
#print axioms recovered_50

local instance recovered_51 : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace

theorem recovered_51_owner_equation : @recovered_51 = ((_root_.discreteMetricSpace ℤ).toPseudoMetricSpace) := by exact congrArg (fun d : MetricSpace ℤ => d.toPseudoMetricSpace) recovered_owner_equation_48
#print axioms recovered_51_owner_equation
#print axioms recovered_51

local instance recovered_52 : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace

theorem recovered_52_owner_equation : @recovered_52 = ((_root_.discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace) := by exact congrArg (fun d : MetricSpace ℤ => d.toPseudoMetricSpace.toUniformSpace) recovered_owner_equation_48
#print axioms recovered_52_owner_equation
#print axioms recovered_52

local instance recovered_53 : TopologicalSpace ℤ :=
  intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem recovered_53_owner_equation : @recovered_53 = ((_root_.discreteMetricSpace ℤ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) := by exact congrArg (fun d : MetricSpace ℤ => d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) recovered_owner_equation_48
#print axioms recovered_53_owner_equation
#print axioms recovered_53

local instance recovered_54 : Bornology ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toBornology

                                                                                                  

theorem recovered_54_owner_equation : @recovered_54 = ((_root_.discreteMetricSpace ℤ).toPseudoMetricSpace.toBornology) := by exact congrArg (fun d : MetricSpace ℤ => d.toPseudoMetricSpace.toBornology) recovered_owner_equation_48
#print axioms recovered_54_owner_equation
#print axioms recovered_54

lemma recovered_55 {m n : ℤ} :
    intDiscreteDist m n < (1 / 2 : ℝ) → m = n := by
  intro hlt
  by_cases h : m = n
  · exact h
  · exfalso
    have hlt' : (1 : ℝ) < (1 / 2 : ℝ) := by
      simpa [intDiscreteDist, h] using hlt
    have hge : (1 : ℝ) ≥ (1 / 2 : ℝ) := by
      norm_num
    exact (not_lt_of_ge hge hlt')
#print axioms recovered_55
alias «helperForProposition_1_29_eq_of_dist_lt_one_half» := recovered_55

lemma recovered_56 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    DiscreteTopology ℤ := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
  letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
  letI : TopologicalSpace ℤ :=
    intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hpos : (0 : ℝ) < (1 : ℝ) := by
    norm_num
  refine DiscreteTopology.of_forall_le_dist (α := ℤ) (r := (1 : ℝ)) hpos ?_
  intro m n hne
  change (1 : ℝ) ≤ intDiscreteDist m n
  simp [intDiscreteDist, hne]
#print axioms recovered_56
alias «helperForProposition_1_29_discreteTopology_intDiscrete» := recovered_56

lemma recovered_57 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    CompleteSpace ℤ := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
  letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
  refine Metric.complete_of_cauchySeq_tendsto (α := ℤ) ?_
  intro u hu
  have hC : ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, dist (u n) (u N) < ε :=
    (Metric.cauchySeq_iff' (α := ℤ) (u := u)).1 hu
  obtain ⟨N, hN⟩ := hC (1 / 2) (by norm_num)
  refine ⟨u N, ?_⟩
  have hconst : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hdist : dist (u n) (u N) < (1 / 2 : ℝ) := hN n hn
    have hdist' : intDiscreteDist (u n) (u N) < (1 / 2 : ℝ) := by
      simpa [intDiscreteDist] using hdist
    exact helperForProposition_1_29_eq_of_dist_lt_one_half hdist'
  exact tendsto_atTop_of_eventually_const (i₀ := N) hconst
#print axioms recovered_57
alias «helperForProposition_1_29_completeSpace_intDiscrete» := recovered_57

lemma recovered_58 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : Bornology ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toBornology
    BoundedSpace ℤ := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
  letI : Bornology ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toBornology
  refine (Metric.boundedSpace_iff (α := ℤ)).2 ?_
  refine ⟨1, ?_⟩
  intro a b
  by_cases h : a = b
  · change intDiscreteDist a b ≤ 1
    simp [intDiscreteDist, h]
  · change intDiscreteDist a b ≤ 1
    simp [intDiscreteDist, h]
#print axioms recovered_58
alias «helperForProposition_1_29_boundedSpace_intDiscrete» := recovered_58

lemma recovered_59 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ¬ CompactSpace ℤ := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
  letI : TopologicalSpace ℤ :=
    intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : DiscreteTopology ℤ := helperForProposition_1_29_discreteTopology_intDiscrete
  intro hcompact
  haveI : CompactSpace ℤ := hcompact
  have hcompact_univ : IsCompact (Set.univ : Set ℤ) := isCompact_univ
  have hfinite : (Set.univ : Set ℤ).Finite := (isCompact_iff_finite).1 hcompact_univ
  exact (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) hfinite
#print axioms recovered_59
alias «helperForProposition_1_29_not_compactSpace_intDiscrete» := recovered_59

theorem recovered_60 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    CompleteSpace ℤ ∧ BoundedSpace ℤ ∧ ¬ CompactSpace ℤ := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  have hcomplete : CompleteSpace ℤ := by
    simpa using helperForProposition_1_29_completeSpace_intDiscrete
  have hbounded : BoundedSpace ℤ := by
    simpa using helperForProposition_1_29_boundedSpace_intDiscrete
  have hnotcompact : ¬ CompactSpace ℤ := by
    simpa using helperForProposition_1_29_not_compactSpace_intDiscrete
  exact ⟨hcomplete, hbounded, hnotcompact⟩
#print axioms recovered_60
alias «int_discreteMetric_complete_bounded_not_compact» := recovered_60
end IntDiscreteMetricInstances

                                                                                            

lemma recovered_61 (z : ℤ) :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
    z ∈ Metric.ball (0 : ℤ) 2 := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
  change dist z (0 : ℤ) < (2 : ℝ)
  change intDiscreteDist z 0 < (2 : ℝ)
  by_cases h : z = 0
  · subst h
    have h02 : (0 : ℝ) < 2 := by
      norm_num
    simpa [intDiscreteDist] using h02
  · have h12 : (1 : ℝ) < 2 := by
      norm_num
    simpa [intDiscreteDist, h] using h12
#print axioms recovered_61
alias «helperForProposition_1_36_mem_ball_zero_two_intDiscrete» := recovered_61

lemma recovered_62 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
    IsBoundedSubset (X:=ℤ) (Set.univ : Set ℤ) := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : PseudoMetricSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace
  refine Or.inr ?_
  refine ⟨(0 : ℤ), (2 : ℝ), ?_, ?_⟩
  · norm_num
  · intro z _
    exact helperForProposition_1_36_mem_ball_zero_two_intDiscrete z
#print axioms recovered_62
alias «helperForProposition_1_36_isBoundedSubset_univ_intDiscrete» := recovered_62

lemma recovered_63 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ¬ IsCompact (Set.univ : Set ℤ) := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  letI : Dist ℤ := ⟨intDiscreteDist⟩
  letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
  letI : TopologicalSpace ℤ :=
    intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : DiscreteTopology ℤ := helperForProposition_1_29_discreteTopology_intDiscrete
  intro hcompact
  have hfinite : (Set.univ : Set ℤ).Finite := (isCompact_iff_finite).1 hcompact
  exact (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) hfinite
#print axioms recovered_63
alias «helperForProposition_1_36_not_isCompact_univ_intDiscrete» := recovered_63

theorem recovered_64 :
    letI : MetricSpace ℤ := intDiscreteMetricSpace
    IsClosed (Set.univ : Set ℤ) ∧ IsBoundedSubset (X:=ℤ) (Set.univ) ∧
      ¬ IsCompactOpenCover (X:=ℤ) (Set.univ) := by
  letI : MetricSpace ℤ := intDiscreteMetricSpace
  refine ⟨?_, ?_, ?_⟩
  · exact isClosed_univ
  · exact helperForProposition_1_36_isBoundedSubset_univ_intDiscrete
  · letI : Dist ℤ := ⟨intDiscreteDist⟩
    letI : UniformSpace ℤ := intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace ℤ :=
      intDiscreteMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    have hnotcompact : ¬ IsCompact (Set.univ : Set ℤ) :=
      helperForProposition_1_36_not_isCompact_univ_intDiscrete
    simpa [IsCompactOpenCover] using hnotcompact
#print axioms recovered_64
alias «int_discrete_closed_bounded_not_compact» := recovered_64
end Section05
end Chap01



end Recovery_F_4324a7372a3996e3d159ee19
