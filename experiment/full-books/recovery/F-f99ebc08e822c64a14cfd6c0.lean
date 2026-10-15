import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section02
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f99ebc08e822c64a14cfd6c0



section Chap01
section Section02

/-  Definition 1.10 (Balls): Let `(X,d)` be a metric space, let `x0 ∈ X`, and let `r > 0`.
The (open) ball in `X` centered at `x0` with radius `r` is the set
`B_{(X,d)}(x0,r) = {x ∈ X : d(x,x0) < r}`. -/

abbrev recovered_0 (X : Type*) [MetricSpace X] (x0 : X) (r : Real) : Set X :=
  Metric.ball x0 r

/-  Definition 1.11 (Interior/exterior/boundary points): Let `(X,d)` be a metric space and `E ⊆ X`.
(1) `x ∈ X` is an interior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ E`.
(2) `x ∈ X` is an exterior point of `E` iff there exists `r > 0` with `B(x,r) ⊆ Eᶜ`.
(3) `x ∈ X` is a boundary point of `E` iff for every `r > 0`, both `B(x,r) ∩ E ≠ ∅`
and `B(x,r) ∩ Eᶜ ≠ ∅`. -/

example : @recovered_0 = @_root_.taoOpenBall := rfl
#print axioms recovered_0

def recovered_1 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E

/-  A point is an exterior point of `E` if some positive ball around it is contained in `Eᶜ`. -/

example : @recovered_1 = @_root_.IsInteriorPoint := rfl
#print axioms recovered_1

def recovered_2 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Eᶜ

/-  A point is a boundary point of `E` if every positive ball meets both `E` and `Eᶜ`. -/

example : @recovered_2 = @_root_.IsExteriorPoint := rfl
#print axioms recovered_2

def recovered_3 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r →
    ((Metric.ball x r) ∩ E).Nonempty ∧ ((Metric.ball x r) ∩ Eᶜ).Nonempty

/-  Interior points defined via balls coincide with membership in `interior`. -/

example : @recovered_3 = @_root_.IsBoundaryPoint := rfl
#print axioms recovered_3

lemma recovered_4 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsInteriorPoint E x ↔ x ∈ interior E := by
  first
  | exact _root_.isInteriorPoint_iff_mem_interior
  | solve | apply _root_.isInteriorPoint_iff_mem_interior <;> assumption

#print axioms recovered_4

lemma recovered_5 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsExteriorPoint E x ↔ x ∈ interior (Eᶜ) := by
  first
  | exact _root_.isExteriorPoint_iff_mem_interior_compl
  | solve | apply _root_.isExteriorPoint_iff_mem_interior_compl <;> assumption

#print axioms recovered_5

lemma recovered_6 {X : Type*} [MetricSpace X] (s : Set X) (x : X) :
    x ∈ closure s ↔ ∀ r : ℝ, 0 < r → ((Metric.ball x r) ∩ s).Nonempty := by
  first
  | exact _root_.mem_closure_iff_forall_ball_inter_nonempty
  | solve | apply _root_.mem_closure_iff_forall_ball_inter_nonempty <;> assumption

#print axioms recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X]
    (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ closure E ∩ closure (Eᶜ) := by
  first
  | exact _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl
  | solve | apply _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl <;> assumption

#print axioms recovered_7

lemma recovered_8 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ frontier E := by
  first
  | exact _root_.isBoundaryPoint_iff_mem_frontier
  | solve | apply _root_.isBoundaryPoint_iff_mem_frontier <;> assumption

#print axioms recovered_8

def recovered_9 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsInteriorPoint E x}

/-  The exterior set of `E` as the set of exterior points. -/

example : @recovered_9 = @_root_.interiorSet := rfl
#print axioms recovered_9

def recovered_10 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsExteriorPoint E x}

/-  The boundary set of `E` as the set of points that are neither interior nor exterior. -/

example : @recovered_10 = @_root_.exteriorSet := rfl
#print axioms recovered_10

def recovered_11 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ¬ IsInteriorPoint E x ∧ ¬ IsExteriorPoint E x}

/-  The book's interior set agrees with `interior`. -/

example : @recovered_11 = @_root_.boundarySet := rfl
#print axioms recovered_11

lemma recovered_12 {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E = interior E := by
  first
  | exact _root_.interiorSet_eq_interior
  | solve | apply _root_.interiorSet_eq_interior <;> assumption

#print axioms recovered_12

lemma recovered_13 {X : Type*} [MetricSpace X] (E : Set X) :
    exteriorSet E = interior (Eᶜ) := by
  first
  | exact _root_.exteriorSet_eq_interior_compl
  | solve | apply _root_.exteriorSet_eq_interior_compl <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type*} [MetricSpace X] (E : Set X) :
    boundarySet E = frontier E := by
  first
  | exact _root_.boundarySet_eq_frontier
  | solve | apply _root_.boundarySet_eq_frontier <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X] (E : Set X) :
    (∀ x0, x0 ∈ interiorSet E → x0 ∈ E) ∧
    (∀ x0, x0 ∈ exteriorSet E → x0 ∉ E) ∧
    (interiorSet E ∩ exteriorSet E = (∅ : Set X)) ∧
    (∀ x0, x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E)) := by
  first
  | exact _root_.proposition_1_11
  | solve | apply _root_.proposition_1_11 <;> assumption

#print axioms recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ interiorSet E → x0 ∈ E := by
  first
  | exact _root_.mem_of_mem_interiorSet
  | solve | apply _root_.mem_of_mem_interiorSet <;> assumption

#print axioms recovered_16

lemma recovered_17 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ exteriorSet E → x0 ∉ E := by
  first
  | exact _root_.mem_compl_of_mem_exteriorSet
  | solve | apply _root_.mem_compl_of_mem_exteriorSet <;> assumption

#print axioms recovered_17

lemma recovered_18 {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∩ exteriorSet E = (∅ : Set X) := by
  first
  | exact _root_.interiorSet_inter_exteriorSet_eq_empty
  | solve | apply _root_.interiorSet_inter_exteriorSet_eq_empty <;> assumption

#print axioms recovered_18

lemma recovered_19 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E) := by
  first
  | exact _root_.mem_or_not_mem_of_mem_boundarySet
  | solve | apply _root_.mem_or_not_mem_of_mem_boundarySet <;> assumption

#print axioms recovered_19

lemma recovered_20 : (1 : ℝ) < 2 := by
  first
  | exact _root_.helperForProposition_1_12_one_lt_two
  | solve | apply _root_.helperForProposition_1_12_one_lt_two <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    interior (Set.Ico (1 : ℝ) 2) = Set.Ioo (1 : ℝ) 2 := by
  first
  | exact _root_.helperForProposition_1_12_interior_Ico
  | solve | apply _root_.helperForProposition_1_12_interior_Ico <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    interior ((Set.Ico (1 : ℝ) 2)ᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ) := by
  first
  | exact _root_.helperForProposition_1_12_interior_compl_Ico
  | solve | apply _root_.helperForProposition_1_12_interior_compl_Ico <;> assumption

#print axioms recovered_22

lemma recovered_23 :
    frontier (Set.Ico (1 : ℝ) 2) = ({1, 2} : Set ℝ) := by
  first
  | exact _root_.helperForProposition_1_12_frontier_Ico
  | solve | apply _root_.helperForProposition_1_12_frontier_Ico <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    let E : Set ℝ := Set.Ico (1 : ℝ) 2
    ; interior E = Set.Ioo (1 : ℝ) 2 ∧
      interior (Eᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ) ∧
      frontier E = ({1, 2} : Set ℝ) ∧
      (1 : ℝ) ∈ E ∩ frontier E ∧
      (2 : ℝ) ∈ frontier E \ E := by
  first
  | exact _root_.real_Ico_interior_exterior_boundary
  | solve | apply _root_.real_Ico_interior_exterior_boundary <;> assumption

#print axioms recovered_24

lemma recovered_25
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ ({x} : Set X) := by
  first
  | exact _root_.helperForProposition_1_13_exists_ball_subset_singleton
  | solve | apply _root_.helperForProposition_1_13_exists_ball_subset_singleton <;> assumption

#print axioms recovered_25

lemma recovered_26
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ E → x ∈ interiorSet E := by
  first
  | exact _root_.helperForProposition_1_13_mem_interiorSet_of_mem
  | solve | apply _root_.helperForProposition_1_13_mem_interiorSet_of_mem <;> assumption

#print axioms recovered_26

lemma recovered_27
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ Eᶜ → x ∈ exteriorSet E := by
  first
  | exact _root_.helperForProposition_1_13_mem_exteriorSet_of_mem_compl
  | solve | apply _root_.helperForProposition_1_13_mem_exteriorSet_of_mem_compl <;> assumption

#print axioms recovered_27

lemma recovered_28
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    boundarySet E = (∅ : Set X) := by
  first
  | exact _root_.helperForProposition_1_13_boundarySet_eq_empty
  | solve | apply _root_.helperForProposition_1_13_boundarySet_eq_empty <;> assumption

#print axioms recovered_28

lemma recovered_29 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    interiorSet E = E ∧ exteriorSet E = Eᶜ ∧ boundarySet E = (∅ : Set X) := by
  first
  | exact _root_.proposition_1_13
  | solve | apply _root_.proposition_1_13 <;> assumption

#print axioms recovered_29

def recovered_30 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty}

/-  A point is adherent to `E` if every positive ball around it meets `E`. -/

example : @recovered_30 = @_root_.closureSet := rfl
#print axioms recovered_30

def recovered_31 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty

/-  Adherent points coincide with membership in `closure`. -/

example : @recovered_31 = @_root_.IsAdherentPoint := rfl
#print axioms recovered_31

lemma recovered_32 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsAdherentPoint E x ↔ x ∈ closure E := by
  first
  | exact _root_.isAdherentPoint_iff_mem_closure
  | solve | apply _root_.isAdherentPoint_iff_mem_closure <;> assumption

#print axioms recovered_32

lemma recovered_33 {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = {x | IsAdherentPoint E x} := by
  first
  | exact _root_.closureSet_eq_setOf_isAdherentPoint
  | solve | apply _root_.closureSet_eq_setOf_isAdherentPoint <;> assumption

#print axioms recovered_33

lemma recovered_34 {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = closure E := by
  first
  | exact _root_.closureSet_eq_closure
  | solve | apply _root_.closureSet_eq_closure <;> assumption

#print axioms recovered_34

lemma recovered_35
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ x0 ∈ closure E := by
  first
  | exact _root_.helperForProposition_1_14_isAdherentPoint_iff_mem_closure
  | solve | apply _root_.helperForProposition_1_14_isAdherentPoint_iff_mem_closure <;> assumption

#print axioms recovered_35

lemma recovered_36
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0 := by
  first
  | exact _root_.helperForProposition_1_14_adherent_iff_interior_or_boundary
  | solve | apply _root_.helperForProposition_1_14_adherent_iff_interior_or_boundary <;> assumption

#print axioms recovered_36

lemma recovered_37
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0) := by
  first
  | exact _root_.helperForProposition_1_14_adherent_iff_exists_seq_tendsto
  | solve | apply _root_.helperForProposition_1_14_adherent_iff_exists_seq_tendsto <;> assumption

#print axioms recovered_37

lemma recovered_38 {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    (IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0) ∧
    (IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0)) := by
  first
  | exact _root_.proposition_1_14
  | solve | apply _root_.proposition_1_14 <;> assumption

#print axioms recovered_38

lemma recovered_39
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.helperForTheorem_1_3_closureSet_eq_compl_exteriorSet
  | solve | apply _root_.helperForTheorem_1_3_closureSet_eq_compl_exteriorSet <;> assumption

#print axioms recovered_39

lemma recovered_40
    {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∪ boundarySet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.helperForTheorem_1_3_interiorSet_union_boundarySet_eq_compl_exteriorSet
  | solve | apply _root_.helperForTheorem_1_3_interiorSet_union_boundarySet_eq_compl_exteriorSet <;> assumption

#print axioms recovered_40

theorem recovered_41
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet
  | solve | apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet <;> assumption

#print axioms recovered_41

lemma recovered_42
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet'
  | solve | apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet' <;> assumption

#print axioms recovered_42

def recovered_43 {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ⊆ E

/-  A set is open in the book's sense if its frontier is disjoint from it. -/

example : @recovered_43 = @_root_.IsClosedSet := rfl
#print axioms recovered_43

def recovered_44 {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ∩ E = (∅ : Set X)

/-  The book's closed-set predicate is equivalent to `IsClosed`. -/

example : @recovered_44 = @_root_.IsOpenSet := rfl
#print axioms recovered_44

lemma recovered_45 {X : Type*} [MetricSpace X] (E : Set X) :
    IsClosedSet E ↔ IsClosed E := by
  first
  | exact _root_.isClosedSet_iff_isClosed
  | solve | apply _root_.isClosedSet_iff_isClosed <;> assumption

#print axioms recovered_45

lemma recovered_46 {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpenSet E ↔ IsOpen E := by
  first
  | exact _root_.isOpenSet_iff_isOpen
  | solve | apply _root_.isOpenSet_iff_isOpen <;> assumption

#print axioms recovered_46

lemma recovered_47 {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) := by
  first
  | exact _root_.proposition_1_15
  | solve | apply _root_.proposition_1_15 <;> assumption

#print axioms recovered_47

lemma recovered_48 {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) := by
  first
  | exact _root_.open_closed_univ_empty
  | solve | apply _root_.open_closed_univ_empty <;> assumption

#print axioms recovered_48

lemma recovered_49 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    IsOpen E ∧ IsClosed E := by
  first
  | exact _root_.proposition_1_16
  | solve | apply _root_.proposition_1_16 <;> assumption

#print axioms recovered_49

lemma recovered_50 {X : Type*} [MetricSpace X] (E : Set X) :
    (IsOpen E ↔ E = interior E) ∧
    (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E) := by
  first
  | exact _root_.helperForProposition_1_17_part_a
  | solve | apply _root_.helperForProposition_1_17_part_a <;> assumption

#print axioms recovered_50

lemma recovered_51 {X : Type*} [MetricSpace X] (E : Set X) :
    (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
    (IsClosed E ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ E) →
        ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E) := by
  first
  | exact _root_.helperForProposition_1_17_part_b
  | solve | apply _root_.helperForProposition_1_17_part_b <;> assumption

#print axioms recovered_51

lemma recovered_52 {X : Type*} [MetricSpace X] :
    (∀ x0 : X, ∀ r : ℝ, 0 < r →
        IsOpen (Metric.ball x0 r) ∧ IsClosed (Metric.closedBall x0 r)) ∧
    (∀ x0 : X, IsClosed ({x0} : Set X)) ∧
    (∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) ∧
    (∀ n : ℕ, ∀ E : Fin n → Set X,
        (∀ i, IsOpen (E i)) → IsOpen (⋂ i, E i)) ∧
    (∀ n : ℕ, ∀ F : Fin n → Set X,
        (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
    (∀ {I : Type*} (E : I → Set X),
        (∀ i, IsOpen (E i)) → IsOpen (⋃ i, E i)) ∧
    (∀ {I : Type*} (F : I → Set X),
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) := by
  first
  | exact _root_.helperForProposition_1_17_parts_c_to_g
  | solve | apply _root_.helperForProposition_1_17_parts_c_to_g <;> assumption

#print axioms recovered_52

lemma recovered_53 {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpen (interior E) ∧
    interior E ⊆ E ∧
    (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
    IsClosed (closure E) ∧
    E ⊆ closure E ∧
    (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K) := by
  first
  | exact _root_.helperForProposition_1_17_part_h
  | solve | apply _root_.helperForProposition_1_17_part_h <;> assumption

#print axioms recovered_53

lemma recovered_54 {X : Type*} [MetricSpace X] :
    (∀ E : Set X,
        (IsOpen E ↔ E = interior E) ∧
        (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E)) ∧
    (∀ E : Set X,
        (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
        (IsClosed E ↔
          ∀ u : ℕ → X, (∀ n, u n ∈ E) →
            ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E)) ∧
    (∀ x0 : X, ∀ r : ℝ, 0 < r →
        IsOpen (Metric.ball x0 r) ∧ IsClosed (Metric.closedBall x0 r)) ∧
    (∀ x0 : X, IsClosed ({x0} : Set X)) ∧
    (∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) ∧
    (∀ n : ℕ, ∀ E : Fin n → Set X,
        (∀ i, IsOpen (E i)) → IsOpen (⋂ i, E i)) ∧
    (∀ n : ℕ, ∀ F : Fin n → Set X,
        (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
    (∀ {I : Type*} (E : I → Set X),
        (∀ i, IsOpen (E i)) → IsOpen (⋃ i, E i)) ∧
    (∀ {I : Type*} (F : I → Set X),
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) ∧
    (∀ E : Set X,
        IsOpen (interior E) ∧
        interior E ⊆ E ∧
        (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
        IsClosed (closure E) ∧
        E ⊆ closure E ∧
        (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K)) := by
  first
  | exact _root_.proposition_1_17
  | solve | apply _root_.proposition_1_17 <;> assumption

#print axioms recovered_54

lemma recovered_55 {X : Type*} [MetricSpace X] :
    (∀ E : Set X,
        (IsOpen E ↔ E = interior E) ∧
        (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E)) ∧
    (∀ E : Set X,
        (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
        (IsClosed E ↔
          ∀ u : ℕ → X, (∀ n, u n ∈ E) →
            ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E)) ∧
    (∀ x0 : X, ∀ r : ℝ, 0 < r →
        IsOpen (Metric.ball x0 r) ∧ IsClosed (Metric.closedBall x0 r)) ∧
    (∀ x0 : X, IsClosed ({x0} : Set X)) ∧
    (∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) ∧
    (∀ n : ℕ, ∀ E : Fin n → Set X,
        (∀ i, IsOpen (E i)) → IsOpen (⋂ i, E i)) ∧
    (∀ n : ℕ, ∀ F : Fin n → Set X,
        (∀ i, IsClosed (F i)) → IsClosed (⋃ i, F i)) ∧
    (∀ {I : Type*} (E : I → Set X),
        (∀ i, IsOpen (E i)) → IsOpen (⋃ i, E i)) ∧
    (∀ {I : Type*} (F : I → Set X),
        (∀ i, IsClosed (F i)) → IsClosed (⋂ i, F i)) ∧
    (∀ E : Set X,
        IsOpen (interior E) ∧
        interior E ⊆ E ∧
        (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
        IsClosed (closure E) ∧
        E ⊆ closure E ∧
        (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K)) := by
  first
  | exact _root_.proposition_1_17'
  | solve | apply _root_.proposition_1_17' <;> assumption

#print axioms recovered_55

lemma recovered_56 : ¬ IsOpen (Set.Ico (1 : ℝ) 2) := by
  first
  | exact _root_.real_Ico_one_two_not_isOpen
  | solve | apply _root_.real_Ico_one_two_not_isOpen <;> assumption

#print axioms recovered_56

lemma recovered_57 : ¬ IsClosed (Set.Ico (1 : ℝ) 2) := by
  first
  | exact _root_.real_Ico_one_two_not_isClosed
  | solve | apply _root_.real_Ico_one_two_not_isClosed <;> assumption

#print axioms recovered_57

lemma recovered_58 :
    ¬ IsOpen ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) := by
  first
  | exact _root_.ulift_Ico_one_two_not_isOpen
  | solve | apply _root_.ulift_Ico_one_two_not_isOpen <;> assumption

#print axioms recovered_58

lemma recovered_59 :
    ¬ IsClosed ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) := by
  first
  | exact _root_.ulift_Ico_one_two_not_isClosed
  | solve | apply _root_.ulift_Ico_one_two_not_isClosed <;> assumption

#print axioms recovered_59

lemma recovered_60 :
    (∀ {X : Type*} [MetricSpace X], IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
      IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X)) ∧
    (∃ (X : Type*), ∃ h : MetricSpace X, ∃ E : Set X, ¬ IsOpen E ∧ ¬ IsClosed E) ∧
    (∀ {X : Type*} [MetricSpace X], ∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) := by
  first
  | exact _root_.proposition_1_35
  | solve | apply _root_.proposition_1_35 <;> assumption

#print axioms recovered_60
end Section02
end Chap01



end Recovery_F_f99ebc08e822c64a14cfd6c0
