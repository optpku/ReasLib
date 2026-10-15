import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part5
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6697d59700875dedf773ae3d



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-  Definition 0.3.26: Sets `A` and `B` have the same cardinality when there exists a
bijection `f : A → B`. The cardinality `|A|` is the equivalence class of all sets with
the same cardinality as `A`. -/

def recovered_0 (A : Type u) (B : Type v) : Prop :=
  Nonempty (A ≃ B)

/-  The book's notion of equal cardinalities matches mathlib's equality of cardinals. -/

example : @recovered_0 = @_root_.sameCardinality := rfl
#print axioms recovered_0

theorem recovered_1 {A : Type u} {B : Type v} :
    sameCardinality A B ↔
      Cardinal.lift.{v, u} (Cardinal.mk A) = Cardinal.lift.{u, v} (Cardinal.mk B) := by
  first
  | exact _root_.sameCardinality_iff_cardinal_eq
  | solve | apply _root_.sameCardinality_iff_cardinal_eq <;> assumption

#print axioms recovered_1

def recovered_2 (A : Type u) : Set (Type u) :=
  {B | sameCardinality A B}

/-  The book's cardinality `|A|` corresponds to the mathlib cardinal `Cardinal.mk A`. -/

example : @recovered_2 = @_root_.cardinalityClass := rfl
#print axioms recovered_2

abbrev recovered_3 (A : Type u) : Cardinal :=
  Cardinal.mk A

/-  Definition 0.3.27: A set has cardinality `n` when it is in bijection with
`{1, 2, …, n}` (or is empty when `n = 0`); such sets are called finite. A set is
infinite if it is not finite. -/

example : @recovered_3 = @_root_.cardinality := rfl
#print axioms recovered_3

def recovered_4 (A : Set α) (n : ℕ) : Prop :=
  Nonempty ((Subtype A) ≃ Fin n)

/-  The book's notion of a finite set: it has the same cardinality as some `{1, …, n}`. -/

example : @recovered_4 = @_root_.elementCollectionCardEq := rfl
#print axioms recovered_4

abbrev recovered_5 (A : Set α) : Prop :=
  ∃ n, elementCollectionCardEq (A := A) n

/-  The book's finite sets correspond to mathlib's `Set.Finite`. -/

example : @recovered_5 = @_root_.finiteElementCollection := rfl
#print axioms recovered_5

theorem recovered_6 {A : Set α} :
    finiteElementCollection (A := A) ↔ Set.Finite A := by
  first
  | exact _root_.finiteElementCollection_iff_setFinite
  | solve | apply _root_.finiteElementCollection_iff_setFinite <;> assumption

#print axioms recovered_6

abbrev recovered_7 (A : Set α) : Prop :=
  ¬ finiteElementCollection (A := A)

/-  The book's infinite sets correspond to mathlib's `Set.Infinite`. -/

example : @recovered_7 = @_root_.infiniteElementCollection := rfl
#print axioms recovered_7

theorem recovered_8 {A : Set α} :
    infiniteElementCollection (A := A) ↔ Set.Infinite A := by
  first
  | exact _root_.infiniteElementCollection_iff_setInfinite
  | solve | apply _root_.infiniteElementCollection_iff_setInfinite <;> assumption

#print axioms recovered_8

def recovered_9 (A : Type u) (B : Type v) : Prop :=
  ∃ f : A → B, Function.Injective f

/-  The book's `|A| ≤ |B|` corresponds to the cardinal inequality of `Cardinal.mk`. -/

example : @recovered_9 = @_root_.cardinalLe := rfl
#print axioms recovered_9

theorem recovered_10 {A : Type u} {B : Type v} :
    cardinalLe A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) ≤ Cardinal.lift.{u, v} (Cardinal.mk B) := by
  first
  | exact _root_.cardinalLe_iff
  | solve | apply _root_.cardinalLe_iff <;> assumption

#print axioms recovered_10

def recovered_11 (A : Type u) (B : Type v) : Prop :=
  cardinalLe A B ∧ ¬ sameCardinality A B

/-  The book's `|A| < |B|` matches the strict inequality of cardinals. -/

example : @recovered_11 = @_root_.cardinalLt := rfl
#print axioms recovered_11

theorem recovered_12 {A : Type u} {B : Type v} :
    cardinalLt A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) < Cardinal.lift.{u, v} (Cardinal.mk B) := by
  first
  | exact _root_.cardinalLt_iff
  | solve | apply _root_.cardinalLt_iff <;> assumption

#print axioms recovered_12

def recovered_13 (A : Set α) : Prop :=
  Nonempty ((Subtype A) ≃ ℕ)


example : @recovered_13 = @_root_.countablyInfiniteElementCollection := rfl
#print axioms recovered_13

theorem recovered_14 {A : Set α} :
    countablyInfiniteElementCollection (A := A) ↔ Cardinal.mk (Subtype A) = Cardinal.aleph0 := by
  first
  | exact _root_.countablyInfiniteElementCollection_iff_cardinal_eq_nat
  | solve | apply _root_.countablyInfiniteElementCollection_iff_cardinal_eq_nat <;> assumption

#print axioms recovered_14

def recovered_15 (A : Set α) : Prop :=
  finiteElementCollection (A := A) ∨ countablyInfiniteElementCollection (A := A)


example : @recovered_15 = @_root_.countableElementCollection := rfl
#print axioms recovered_15

def recovered_16 (A : Set α) : Prop :=
  ¬ countableElementCollection (A := A)


example : @recovered_16 = @_root_.uncountableElementCollection := rfl
#print axioms recovered_16

theorem recovered_17 {A : Set α} :
    countableElementCollection (A := A) ↔ Set.Countable A := by
  first
  | exact _root_.countableElementCollection_iff_setCountable
  | solve | apply _root_.countableElementCollection_iff_setCountable <;> assumption

#print axioms recovered_17

theorem recovered_18 {A : Set α} :
    uncountableElementCollection (A := A) ↔ ¬ Set.Countable A := by
  first
  | exact _root_.uncountableElementCollection_iff_not_setCountable
  | solve | apply _root_.uncountableElementCollection_iff_not_setCountable <;> assumption

#print axioms recovered_18

def recovered_19 : Set ℕ := {n | Even n}

/-  The map `n ↦ 2n` is a bijection from `ℕ` onto the even naturals. -/

example : @recovered_19 = @_root_.evenNaturals := rfl
#print axioms recovered_19

lemma recovered_20 :
    Function.Bijective
      (fun n : ℕ => (⟨2 * n, by
        change Even (2 * n)
        exact even_two_mul n⟩ : Subtype evenNaturals)) := by
  first
  | exact _root_.evenNaturals_map_bijective
  | solve | apply _root_.evenNaturals_map_bijective <;> assumption

#print axioms recovered_20

lemma recovered_21 : Nonempty (ℕ ≃ Subtype evenNaturals) := by
  first
  | exact _root_.equiv_nat_evenNaturals
  | solve | apply _root_.equiv_nat_evenNaturals <;> assumption

#print axioms recovered_21

theorem recovered_22 :
    sameCardinality (Subtype evenNaturals) ℕ := by
  first
  | exact _root_.evenNaturals_sameCardinality_nat
  | solve | apply _root_.evenNaturals_sameCardinality_nat <;> assumption

#print axioms recovered_22

theorem recovered_23 :
    countablyInfiniteElementCollection (A := (Set.univ : Set (ℕ × ℕ))) := by
  first
  | exact _root_.natProd_countablyInfinite
  | solve | apply _root_.natProd_countablyInfinite <;> assumption

#print axioms recovered_23

lemma recovered_24 : Nonempty (ℚ ≃ ℕ) := by
  first
  | exact _root_.rat_equiv_nat
  | solve | apply _root_.rat_equiv_nat <;> assumption

#print axioms recovered_24

theorem recovered_25 :
    countablyInfiniteElementCollection (A := (Set.univ : Set ℚ)) := by
  first
  | exact _root_.rationals_countablyInfinite
  | solve | apply _root_.rationals_countablyInfinite <;> assumption

#print axioms recovered_25

abbrev recovered_26 (A : Set α) : Set (Set α) :=
  𝒫 A

/-  The book's power set of `A` is mathlib's `𝒫 A`. -/

example : @recovered_26 = @_root_.powerSetElementCollection := rfl
#print axioms recovered_26

theorem recovered_27 (A : Set α) :
    powerSetElementCollection (A := A) = 𝒫 A := by
  first
  | exact _root_.powerSetElementCollection_eq
  | solve | apply _root_.powerSetElementCollection_eq <;> assumption

#print axioms recovered_27

theorem recovered_28 {A : Set α} {B : Set α} :
    B ∈ powerSetElementCollection (A := A) ↔ B ⊆ A := by
  first
  | exact _root_.mem_powerSetElementCollection
  | solve | apply _root_.mem_powerSetElementCollection <;> assumption

#print axioms recovered_28

theorem recovered_29 (A : Type u) : Cardinal.mk A < Cardinal.mk (Set A) := by
  first
  | exact _root_.cantor_cardinal_lt
  | solve | apply _root_.cantor_cardinal_lt <;> assumption

#print axioms recovered_29

theorem recovered_30 (A : Type u) (f : A → Set A) :
    ¬ Function.Surjective f := by
  first
  | exact _root_.no_surjection_to_powerSet
  | solve | apply _root_.no_surjection_to_powerSet <;> assumption

#print axioms recovered_30
end Section03
end Chap00



end Recovery_F_6697d59700875dedf773ae3d
