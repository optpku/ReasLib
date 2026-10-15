import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part1
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a4228e94ced14195ee7fc461



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-  Definition 0.3.1: A set is a collection of objects called elements or
members. A set with no objects is the empty set, written `∅` (or `{}`). -/

abbrev recovered_0 (α : Type u) := Set α

/-  The empty set from Definition 0.3.1 is mathlib's `∅`. -/

example : @recovered_0 = @_root_.ElementCollection := rfl
#print axioms recovered_0

abbrev recovered_1 (α : Type u) : ElementCollection α :=
  (∅ : Set α)

/-  The book's notion of set coincides with mathlib's `Set`. -/

example : @recovered_1 = @_root_.emptyElementCollection := rfl
#print axioms recovered_1

theorem recovered_2 (α : Type u) : ElementCollection α = Set α := by
  first
  | exact _root_.elementCollection_eq_set
  | solve | apply _root_.elementCollection_eq_set <;> assumption

#print axioms recovered_2

abbrev recovered_3 {α : Type u} (A B : ElementCollection α) : Prop :=
  A ⊆ B

/-  The book's notion of subset is mathlib's `⊆`. -/

example : @recovered_3 = @_root_.subsetElementCollection := rfl
#print axioms recovered_3

theorem recovered_4 {α : Type u} {A B : ElementCollection α} :
    subsetElementCollection A B ↔ A ⊆ B := by
  first
  | exact _root_.subsetElementCollection_iff
  | solve | apply _root_.subsetElementCollection_iff <;> assumption

#print axioms recovered_4

theorem recovered_5 {α : Type u} {A B : ElementCollection α} :
    A = B ↔ subsetElementCollection A B ∧ subsetElementCollection B A := by
  first
  | exact _root_.elementCollection_eq_iff_subset_subset
  | solve | apply _root_.elementCollection_eq_iff_subset_subset <;> assumption

#print axioms recovered_5

abbrev recovered_6 {α : Type u} (A B : ElementCollection α) : Prop :=
  subsetElementCollection A B ∧ A ≠ B

/-  The book's notion of proper subset coincides with mathlib's strict subset `⊂`. -/

example : @recovered_6 = @_root_.properSubsetElementCollection := rfl
#print axioms recovered_6

theorem recovered_7 {α : Type u} {A B : ElementCollection α} :
    properSubsetElementCollection A B ↔ A ⊂ B := by
  first
  | exact _root_.properSubsetElementCollection_iff
  | solve | apply _root_.properSubsetElementCollection_iff <;> assumption

#print axioms recovered_7

def recovered_8 : Set ℝ :=
  Set.range fun n : ℕ => (n : ℝ)

/-  Example 0.3.3 (continued). -/

example : @recovered_8 = @_root_.naturalsInReals := rfl
#print axioms recovered_8

def recovered_9 : Set ℝ :=
  Set.range fun z : ℤ => (z : ℝ)

/-  Example 0.3.3 (continued). -/

example : @recovered_9 = @_root_.integersInReals := rfl
#print axioms recovered_9

def recovered_10 : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

/-  Example 0.3.3 (continued). -/

example : @recovered_10 = @_root_.rationalsInReals := rfl
#print axioms recovered_10

def recovered_11 : Set ℝ :=
  Set.range fun m : ℕ => (2 * m : ℝ)

/-  Example 0.3.3: The canonical embeddings realize the chain `ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ`. -/

example : @recovered_11 = @_root_.evenNaturalsInReals := rfl
#print axioms recovered_11

theorem recovered_12 :
    naturalsInReals ⊆ integersInReals := by
  first
  | exact _root_.naturalsInReals_subset_integersInReals
  | solve | apply _root_.naturalsInReals_subset_integersInReals <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    integersInReals ⊆ rationalsInReals := by
  first
  | exact _root_.integersInReals_subset_rationalsInReals
  | solve | apply _root_.integersInReals_subset_rationalsInReals <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    rationalsInReals ⊆ (Set.univ : Set ℝ) := by
  first
  | exact _root_.rationalsInReals_subset_reals
  | solve | apply _root_.rationalsInReals_subset_reals <;> assumption

#print axioms recovered_14

abbrev recovered_15 (A B : ElementCollection α) : ElementCollection α :=
  A ∪ B


example : @recovered_15 = @_root_.unionElementCollection := rfl
#print axioms recovered_15

theorem recovered_16 {A B : ElementCollection α} {x : α} :
    x ∈ unionElementCollection A B ↔ x ∈ A ∨ x ∈ B := by
  first
  | exact _root_.mem_unionElementCollection
  | solve | apply _root_.mem_unionElementCollection <;> assumption

#print axioms recovered_16

abbrev recovered_17 (A B : ElementCollection α) :
    ElementCollection α :=
  A ∩ B


example : @recovered_17 = @_root_.intersectionElementCollection := rfl
#print axioms recovered_17

theorem recovered_18 {A B : ElementCollection α} {x : α} :
    x ∈ intersectionElementCollection A B ↔ x ∈ A ∧ x ∈ B := by
  first
  | exact _root_.mem_intersectionElementCollection
  | solve | apply _root_.mem_intersectionElementCollection <;> assumption

#print axioms recovered_18

abbrev recovered_19 (A B : ElementCollection α) :
    ElementCollection α :=
  A \ B


example : @recovered_19 = @_root_.relativeComplementElementCollection := rfl
#print axioms recovered_19

theorem recovered_20 {A B : ElementCollection α} {x : α} :
    x ∈ relativeComplementElementCollection A B ↔ x ∈ A ∧ x ∉ B := by
  first
  | exact _root_.mem_relativeComplementElementCollection
  | solve | apply _root_.mem_relativeComplementElementCollection <;> assumption

#print axioms recovered_20

abbrev recovered_21 (B : ElementCollection α) : ElementCollection α :=
  Set.compl B


example : @recovered_21 = @_root_.complementElementCollection := rfl
#print axioms recovered_21

theorem recovered_22 {B : ElementCollection α} {x : α} :
    x ∈ complementElementCollection B ↔ x ∉ B := by
  first
  | exact _root_.mem_complementElementCollection
  | solve | apply _root_.mem_complementElementCollection <;> assumption

#print axioms recovered_22

abbrev recovered_23 (A B : ElementCollection α) : Prop :=
  Disjoint A B


example : @recovered_23 = @_root_.disjointElementCollections := rfl
#print axioms recovered_23

theorem recovered_24 {A B : ElementCollection α} :
    disjointElementCollections A B ↔ A ∩ B = (∅ : Set α) := by
  first
  | exact _root_.disjointElementCollections_iff
  | solve | apply _root_.disjointElementCollections_iff <;> assumption

#print axioms recovered_24

lemma recovered_25 {B C : Set α} : (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ := by
  first
  | exact _root_.deMorgan_compl_union
  | solve | apply _root_.deMorgan_compl_union <;> assumption

#print axioms recovered_25

lemma recovered_26 {B C : Set α} : (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ := by
  first
  | exact _root_.deMorgan_compl_inter
  | solve | apply _root_.deMorgan_compl_inter <;> assumption

#print axioms recovered_26

lemma recovered_27 {A B C : Set α} :
    A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  first
  | exact _root_.deMorgan_diff_union
  | solve | apply _root_.deMorgan_diff_union <;> assumption

#print axioms recovered_27

lemma recovered_28 {A B C : Set α} :
    A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  first
  | exact _root_.deMorgan_diff_inter
  | solve | apply _root_.deMorgan_diff_inter <;> assumption

#print axioms recovered_28

theorem recovered_29 {A B C : Set α} :
    (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ ∧
      (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ ∧
        A \ (B ∪ C) = (A \ B) ∩ (A \ C) ∧
          A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  first
  | exact _root_.deMorgan_sets
  | solve | apply _root_.deMorgan_sets <;> assumption

#print axioms recovered_29
end Section03
end Chap00



end Recovery_F_a4228e94ced14195ee7fc461
