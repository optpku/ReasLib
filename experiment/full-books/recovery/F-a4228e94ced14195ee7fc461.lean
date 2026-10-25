import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a4228e94ced14195ee7fc461



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

                                                                         
                                                                          

abbrev recovered_0 (α : Type u) := Set α

                                                            

example : @recovered_0 = (by first | exact @_root_.ElementCollection | (apply _root_.ElementCollection <;> assumption) | (intros; apply _root_.ElementCollection <;> assumption)) := rfl
#print axioms recovered_0

abbrev recovered_1 (α : Type u) : ElementCollection α :=
  (∅ : Set α)

                                                               

example : @recovered_1 = (by first | exact @_root_.emptyElementCollection | (apply _root_.emptyElementCollection <;> assumption) | (intros; apply _root_.emptyElementCollection <;> assumption)) := rfl
#print axioms recovered_1

theorem recovered_2 (α : Type u) : ElementCollection α = Set α := by
  first
  | exact _root_.elementCollection_eq_set
  | exact _root_.elementCollection_eq_set (α := α)
  | solve | apply _root_.elementCollection_eq_set <;> assumption
  | solve | symm; apply _root_.elementCollection_eq_set <;> assumption

#print axioms recovered_2

abbrev recovered_3 {α : Type u} (A B : ElementCollection α) : Prop :=
  A ⊆ B

                                                    

example : @recovered_3 = (by first | exact @_root_.subsetElementCollection | (apply _root_.subsetElementCollection <;> assumption) | (intros; apply _root_.subsetElementCollection <;> assumption)) := rfl
#print axioms recovered_3

theorem recovered_4 {α : Type u} {A B : ElementCollection α} :
    subsetElementCollection A B ↔ A ⊆ B := by
  first
  | exact _root_.subsetElementCollection_iff
  | exact _root_.subsetElementCollection_iff (α := α) (A := A) (B := B)
  | solve | apply _root_.subsetElementCollection_iff <;> assumption
  | solve | symm; apply _root_.subsetElementCollection_iff <;> assumption

#print axioms recovered_4

theorem recovered_5 {α : Type u} {A B : ElementCollection α} :
    A = B ↔ subsetElementCollection A B ∧ subsetElementCollection B A := by
  first
  | exact _root_.elementCollection_eq_iff_subset_subset
  | exact _root_.elementCollection_eq_iff_subset_subset (α := α) (A := A) (B := B)
  | solve | apply _root_.elementCollection_eq_iff_subset_subset <;> assumption
  | solve | symm; apply _root_.elementCollection_eq_iff_subset_subset <;> assumption

#print axioms recovered_5

abbrev recovered_6 {α : Type u} (A B : ElementCollection α) : Prop :=
  subsetElementCollection A B ∧ A ≠ B

                                                                                     

example : @recovered_6 = (by first | exact @_root_.properSubsetElementCollection | (apply _root_.properSubsetElementCollection <;> assumption) | (intros; apply _root_.properSubsetElementCollection <;> assumption)) := rfl
#print axioms recovered_6

theorem recovered_7 {α : Type u} {A B : ElementCollection α} :
    properSubsetElementCollection A B ↔ A ⊂ B := by
  first
  | exact _root_.properSubsetElementCollection_iff
  | exact _root_.properSubsetElementCollection_iff (α := α) (A := A) (B := B)
  | solve | apply _root_.properSubsetElementCollection_iff <;> assumption
  | solve | symm; apply _root_.properSubsetElementCollection_iff <;> assumption

#print axioms recovered_7

def recovered_8 : Set ℝ :=
  Set.range fun n : ℕ => (n : ℝ)

                                 

example : @recovered_8 = (by first | exact @_root_.naturalsInReals | (apply _root_.naturalsInReals <;> assumption) | (intros; apply _root_.naturalsInReals <;> assumption)) := rfl
#print axioms recovered_8

def recovered_9 : Set ℝ :=
  Set.range fun z : ℤ => (z : ℝ)

                                 

example : @recovered_9 = (by first | exact @_root_.integersInReals | (apply _root_.integersInReals <;> assumption) | (intros; apply _root_.integersInReals <;> assumption)) := rfl
#print axioms recovered_9

def recovered_10 : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

                                 

example : @recovered_10 = (by first | exact @_root_.rationalsInReals | (apply _root_.rationalsInReals <;> assumption) | (intros; apply _root_.rationalsInReals <;> assumption)) := rfl
#print axioms recovered_10

def recovered_11 : Set ℝ :=
  Set.range fun m : ℕ => (2 * m : ℝ)

                                                                                 

example : @recovered_11 = (by first | exact @_root_.evenNaturalsInReals | (apply _root_.evenNaturalsInReals <;> assumption) | (intros; apply _root_.evenNaturalsInReals <;> assumption)) := rfl
#print axioms recovered_11

theorem recovered_12 :
    naturalsInReals ⊆ integersInReals := by
  first
  | exact _root_.naturalsInReals_subset_integersInReals
  | solve | apply _root_.naturalsInReals_subset_integersInReals <;> assumption
  | solve | symm; apply _root_.naturalsInReals_subset_integersInReals <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    integersInReals ⊆ rationalsInReals := by
  first
  | exact _root_.integersInReals_subset_rationalsInReals
  | solve | apply _root_.integersInReals_subset_rationalsInReals <;> assumption
  | solve | symm; apply _root_.integersInReals_subset_rationalsInReals <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    rationalsInReals ⊆ (Set.univ : Set ℝ) := by
  first
  | exact _root_.rationalsInReals_subset_reals
  | solve | apply _root_.rationalsInReals_subset_reals <;> assumption
  | solve | symm; apply _root_.rationalsInReals_subset_reals <;> assumption

#print axioms recovered_14

abbrev recovered_15 (A B : ElementCollection α) : ElementCollection α :=
  A ∪ B


example : @recovered_15 = (by first | exact @_root_.unionElementCollection | (apply _root_.unionElementCollection <;> assumption) | (intros; apply _root_.unionElementCollection <;> assumption)) := rfl
#print axioms recovered_15

theorem recovered_16 {A B : ElementCollection α} {x : α} :
    x ∈ unionElementCollection A B ↔ x ∈ A ∨ x ∈ B := by
  first
  | exact _root_.mem_unionElementCollection
  | exact _root_.mem_unionElementCollection (A := A) (B := B) (x := x)
  | solve | apply _root_.mem_unionElementCollection <;> assumption
  | solve | symm; apply _root_.mem_unionElementCollection <;> assumption

#print axioms recovered_16

abbrev recovered_17 (A B : ElementCollection α) :
    ElementCollection α :=
  A ∩ B


example : @recovered_17 = (by first | exact @_root_.intersectionElementCollection | (apply _root_.intersectionElementCollection <;> assumption) | (intros; apply _root_.intersectionElementCollection <;> assumption)) := rfl
#print axioms recovered_17

theorem recovered_18 {A B : ElementCollection α} {x : α} :
    x ∈ intersectionElementCollection A B ↔ x ∈ A ∧ x ∈ B := by
  first
  | exact _root_.mem_intersectionElementCollection
  | exact _root_.mem_intersectionElementCollection (A := A) (B := B) (x := x)
  | solve | apply _root_.mem_intersectionElementCollection <;> assumption
  | solve | symm; apply _root_.mem_intersectionElementCollection <;> assumption

#print axioms recovered_18

abbrev recovered_19 (A B : ElementCollection α) :
    ElementCollection α :=
  A \ B


example : @recovered_19 = (by first | exact @_root_.relativeComplementElementCollection | (apply _root_.relativeComplementElementCollection <;> assumption) | (intros; apply _root_.relativeComplementElementCollection <;> assumption)) := rfl
#print axioms recovered_19

theorem recovered_20 {A B : ElementCollection α} {x : α} :
    x ∈ relativeComplementElementCollection A B ↔ x ∈ A ∧ x ∉ B := by
  first
  | exact _root_.mem_relativeComplementElementCollection
  | exact _root_.mem_relativeComplementElementCollection (A := A) (B := B) (x := x)
  | solve | apply _root_.mem_relativeComplementElementCollection <;> assumption
  | solve | symm; apply _root_.mem_relativeComplementElementCollection <;> assumption

#print axioms recovered_20

abbrev recovered_21 (B : ElementCollection α) : ElementCollection α :=
  Set.compl B


example : @recovered_21 = (by first | exact @_root_.complementElementCollection | (apply _root_.complementElementCollection <;> assumption) | (intros; apply _root_.complementElementCollection <;> assumption)) := rfl
#print axioms recovered_21

theorem recovered_22 {B : ElementCollection α} {x : α} :
    x ∈ complementElementCollection B ↔ x ∉ B := by
  first
  | exact _root_.mem_complementElementCollection
  | exact _root_.mem_complementElementCollection (B := B) (x := x)
  | solve | apply _root_.mem_complementElementCollection <;> assumption
  | solve | symm; apply _root_.mem_complementElementCollection <;> assumption

#print axioms recovered_22

abbrev recovered_23 (A B : ElementCollection α) : Prop :=
  Disjoint A B


example : @recovered_23 = (by first | exact @_root_.disjointElementCollections | (apply _root_.disjointElementCollections <;> assumption) | (intros; apply _root_.disjointElementCollections <;> assumption)) := rfl
#print axioms recovered_23

theorem recovered_24 {A B : ElementCollection α} :
    disjointElementCollections A B ↔ A ∩ B = (∅ : Set α) := by
  first
  | exact _root_.disjointElementCollections_iff
  | exact _root_.disjointElementCollections_iff (A := A) (B := B)
  | solve | apply _root_.disjointElementCollections_iff <;> assumption
  | solve | symm; apply _root_.disjointElementCollections_iff <;> assumption

#print axioms recovered_24

lemma recovered_25 {B C : Set α} : (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ := by
  first
  | exact _root_.deMorgan_compl_union
  | exact _root_.deMorgan_compl_union (B := B) (C := C)
  | solve | apply _root_.deMorgan_compl_union <;> assumption
  | solve | symm; apply _root_.deMorgan_compl_union <;> assumption

#print axioms recovered_25

lemma recovered_26 {B C : Set α} : (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ := by
  first
  | exact _root_.deMorgan_compl_inter
  | exact _root_.deMorgan_compl_inter (B := B) (C := C)
  | solve | apply _root_.deMorgan_compl_inter <;> assumption
  | solve | symm; apply _root_.deMorgan_compl_inter <;> assumption

#print axioms recovered_26

lemma recovered_27 {A B C : Set α} :
    A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  first
  | exact _root_.deMorgan_diff_union
  | exact _root_.deMorgan_diff_union (A := A) (B := B) (C := C)
  | solve | apply _root_.deMorgan_diff_union <;> assumption
  | solve | symm; apply _root_.deMorgan_diff_union <;> assumption

#print axioms recovered_27

lemma recovered_28 {A B C : Set α} :
    A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  first
  | exact _root_.deMorgan_diff_inter
  | exact _root_.deMorgan_diff_inter (A := A) (B := B) (C := C)
  | solve | apply _root_.deMorgan_diff_inter <;> assumption
  | solve | symm; apply _root_.deMorgan_diff_inter <;> assumption

#print axioms recovered_28

theorem recovered_29 {A B C : Set α} :
    (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ ∧
      (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ ∧
        A \ (B ∪ C) = (A \ B) ∩ (A \ C) ∧
          A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  first
  | exact _root_.deMorgan_sets
  | exact _root_.deMorgan_sets (A := A) (B := B) (C := C)
  | solve | apply _root_.deMorgan_sets <;> assumption
  | solve | symm; apply _root_.deMorgan_sets <;> assumption

#print axioms recovered_29
end Section03
end Chap00



end Recovery_F_a4228e94ced14195ee7fc461
