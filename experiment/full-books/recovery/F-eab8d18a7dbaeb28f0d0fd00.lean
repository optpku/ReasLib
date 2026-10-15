import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part4
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eab8d18a7dbaeb28f0d0fd00



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-  Definition 0.3.19: For a set `A`, a binary relation on `A` is a subset `R ⊆ A × A`
of ordered pairs where the relation is said to hold; we write `a R b` instead of
`(a, b) ∈ R`. -/

abbrev recovered_0 (A : Set α) : Type _ :=
  Set (Subtype A × Subtype A)

/-  The book's binary relations on a set `A` correspond to mathlib relations on the
subtype of `A`. -/

example : @recovered_0 = @_root_.BinaryRelationOn := rfl
#print axioms recovered_0

def recovered_1 (A : Set α) :
    BinaryRelationOn A ≃ (Subtype A → Subtype A → Prop) := by
  classical
  refine
    { toFun := fun R x y => (x, y) ∈ R
      invFun := fun r => {p | r p.1 p.2}
      left_inv := ?_
      right_inv := ?_ }
  · intro R; ext p; rfl
  · intro r; funext x y; rfl

/-  Example 0.3.20: On the finite set `A = {1,2,3}` the relation `<` corresponds to the
set of pairs `{(1,2), (1,3), (2,3)}`, so `1 < 2` holds but `3 < 1` does not. The relation
`=` is given by `{(1,1), (2,2), (3,3)}`. Any subset of `A × A` is a relation; for example
`† = {(1,2), (2,1), (2,3), (3,1)}` satisfies `1 † 2` and `3 † 1` but not `1 † 3`. -/

example : @recovered_1 = @_root_.binaryRelationOn_equiv_relation := rfl
#print axioms recovered_1

def recovered_2 : Set ℕ := {x | x = 1 ∨ x = 2 ∨ x = 3}


example : @recovered_2 = @_root_.finiteExampleSet := rfl
#print axioms recovered_2

def recovered_3 : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3)}


example : @recovered_3 = @_root_.exampleLtRelationPairs := rfl
#print axioms recovered_3

def recovered_4 : Set (ℕ × ℕ) :=
  {p | p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3)}


example : @recovered_4 = @_root_.exampleEqRelationPairs := rfl
#print axioms recovered_4

def recovered_5 : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 3) ∨ p = (3, 1)}


example : @recovered_5 = @_root_.daggerRelationPairs := rfl
#print axioms recovered_5

theorem recovered_6 :
    (1, 2) ∈ exampleLtRelationPairs ∧ (3, 1) ∉ exampleLtRelationPairs ∧
      (1, 1) ∈ exampleEqRelationPairs ∧ (3, 3) ∈ exampleEqRelationPairs ∧
        (1, 2) ∈ daggerRelationPairs ∧ (3, 1) ∈ daggerRelationPairs ∧
          (1, 3) ∉ daggerRelationPairs := by
  first
  | exact _root_.example_relation_membership
  | solve | apply _root_.example_relation_membership <;> assumption

#print axioms recovered_6

abbrev recovered_7 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Reflexive R

/-  The book's reflexive relation on `A` is mathlib's `Reflexive` predicate on the
underlying relation on `Subtype A`. -/

example : @recovered_7 = @_root_.ReflexiveRelationOn := rfl
#print axioms recovered_7

theorem recovered_8 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    ReflexiveRelationOn A R ↔ Reflexive R := by
  first
  | exact _root_.reflexiveRelationOn_iff
  | solve | apply _root_.reflexiveRelationOn_iff <;> assumption

#print axioms recovered_8

abbrev recovered_9 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Symmetric R


example : @recovered_9 = @_root_.SymmetricRelationOn := rfl
#print axioms recovered_9

theorem recovered_10 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    SymmetricRelationOn A R ↔ Symmetric R := by
  first
  | exact _root_.symmetricRelationOn_iff
  | solve | apply _root_.symmetricRelationOn_iff <;> assumption

#print axioms recovered_10

abbrev recovered_11 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Transitive R


example : @recovered_11 = @_root_.TransitiveRelationOn := rfl
#print axioms recovered_11

theorem recovered_12 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    TransitiveRelationOn A R ↔ Transitive R := by
  first
  | exact _root_.transitiveRelationOn_iff
  | solve | apply _root_.transitiveRelationOn_iff <;> assumption

#print axioms recovered_12

abbrev recovered_13 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  ReflexiveRelationOn A R ∧ SymmetricRelationOn A R ∧ TransitiveRelationOn A R

/-  The book's equivalence relations on `A` coincide with mathlib's `Equivalence`
structure for relations on `Subtype A`. -/

example : @recovered_13 = @_root_.equivalenceRelationOn := rfl
#print axioms recovered_13

theorem recovered_14 (A : Set α)
    (R : Subtype A → Subtype A → Prop) :
    equivalenceRelationOn A R ↔ Equivalence R := by
  first
  | exact _root_.equivalenceRelationOn_iff_equivalence
  | solve | apply _root_.equivalenceRelationOn_iff_equivalence <;> assumption

#print axioms recovered_14

def recovered_15 : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 < y.1


example : @recovered_15 = @_root_.exampleRelationLtOnA := rfl
#print axioms recovered_15

def recovered_16 : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 ≤ y.1


example : @recovered_16 = @_root_.exampleRelationLeOnA := rfl
#print axioms recovered_16

def recovered_17 (x y : Subtype finiteExampleSet) : Prop :=
  (x.1 ≤ 2 ∧ y.1 ≤ 2) ∨ (x.1 = 3 ∧ y.1 = 3)

/-  Any element of `finiteExampleSet` is at most `2` or equal to `3`. -/

example : @recovered_17 = @_root_.exampleStarRelation := rfl
#print axioms recovered_17

lemma recovered_18 (x : Subtype finiteExampleSet) :
    x.1 ≤ 2 ∨ x.1 = 3 := by
  first
  | exact _root_.finiteExampleSet_le2_or_eq3
  | solve | apply _root_.finiteExampleSet_le2_or_eq3 <;> assumption

#print axioms recovered_18

theorem recovered_19 :
    Transitive exampleRelationLtOnA ∧ ¬ Reflexive exampleRelationLtOnA ∧
      ¬ Symmetric exampleRelationLtOnA := by
  first
  | exact _root_.exampleRelationLt_properties
  | solve | apply _root_.exampleRelationLt_properties <;> assumption

#print axioms recovered_19

theorem recovered_20 :
    Reflexive exampleRelationLeOnA ∧ Transitive exampleRelationLeOnA ∧
      ¬ Symmetric exampleRelationLeOnA := by
  first
  | exact _root_.exampleRelationLe_properties
  | solve | apply _root_.exampleRelationLe_properties <;> assumption

#print axioms recovered_20

theorem recovered_21 : Equivalence exampleStarRelation := by
  first
  | exact _root_.exampleStarRelation_equivalence
  | solve | apply _root_.exampleStarRelation_equivalence <;> assumption

#print axioms recovered_21

def recovered_22 (A : Set α) (R : Subtype A → Subtype A → Prop) (a : Subtype A) :
    Set (Subtype A) :=
  {x | R a x}

/-  The book's equivalence class agrees with the class coming from the `Setoid` built from
the equivalence relation `R` on `A`. -/

example : @recovered_22 = @_root_.equivalenceClass := rfl
#print axioms recovered_22

theorem recovered_23 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a : Subtype A) :
    equivalenceClass A R a =
      {x : Subtype A | ({ r := R, iseqv := hR } : Setoid (Subtype A)).r a x} := by
  first
  | exact _root_.equivalenceClass_eq_setoid_r
  | solve | apply _root_.equivalenceClass_eq_setoid_r <;> assumption

#print axioms recovered_23

theorem recovered_24 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a : Subtype A) :
    a ∈ equivalenceClass A R a ∧
      ∀ b : Subtype A,
        a ∈ equivalenceClass A R b → equivalenceClass A R b = equivalenceClass A R a := by
  first
  | exact _root_.equivalenceClass_unique
  | solve | apply _root_.equivalenceClass_unique <;> assumption

#print axioms recovered_24

theorem recovered_25 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a b : Subtype A) :
    R a b ↔ equivalenceClass A R a = equivalenceClass A R b := by
  first
  | exact _root_.related_iff_equivalenceClass_eq
  | solve | apply _root_.related_iff_equivalenceClass_eq <;> assumption

#print axioms recovered_25

def recovered_26 : Type :=
  {p : ℤ × ℕ // 0 < p.2}


example : @recovered_26 = @_root_.RatPair := rfl
#print axioms recovered_26

def recovered_27 (p q : RatPair) : Prop :=
  p.1.1 * (q.1.2 : ℤ) = q.1.1 * (p.1.2 : ℤ)

/-  The relation used to define rationals as pairs is an equivalence relation. -/

example : @recovered_27 = @_root_.ratPairRel := rfl
#print axioms recovered_27

theorem recovered_28 : Equivalence ratPairRel := by
  first
  | exact _root_.ratPairRel_equivalence
  | solve | apply _root_.ratPairRel_equivalence <;> assumption

#print axioms recovered_28

def recovered_29 : Setoid RatPair :=
  { r := ratPairRel
    iseqv := ratPairRel_equivalence }

/-  Rational numbers as the quotient of integer–natural pairs by the relation `(a, b) ∼ (c, d)`
when `a * d = b * c`. -/

example : @recovered_29 = @_root_.ratPairSetoid := rfl
#print axioms recovered_29

abbrev recovered_30 : Type :=
  Quot ratPairSetoid

/-  Interpret a numerator–denominator pair as a rational number. -/

example : @recovered_30 = @_root_.rationalNumbersQuot := rfl
#print axioms recovered_30

def recovered_31 (p : RatPair) : ℚ :=
  (p.1.1 : ℚ) / (p.1.2 : ℚ)

/-  Cross-multiplication characterizes when two pairs represent the same rational. -/

example : @recovered_31 = @_root_.ratPairToRat := rfl
#print axioms recovered_31

lemma recovered_32 (p q : RatPair) :
    ratPairRel p q ↔ ratPairToRat p = ratPairToRat q := by
  first
  | exact _root_.ratPairRel_iff_toRat_eq
  | solve | apply _root_.ratPairRel_iff_toRat_eq <;> assumption

#print axioms recovered_32

noncomputable def recovered_33 : rationalNumbersQuot ≃ ℚ := by
  classical
  refine
    { toFun := Quot.lift ratPairToRat (fun p q h => (ratPairRel_iff_toRat_eq p q).1 h)
      invFun := fun q =>
        Quot.mk _ ⟨(q.num, q.den), by
          have h := Rat.den_pos q
          simpa using h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    refine Quot.induction_on x ?_
    intro p
    apply Quot.sound
    have h :
        ratPairToRat
            ⟨((ratPairToRat p).num, (ratPairToRat p).den), by
              have h := Rat.den_pos (ratPairToRat p)
              simpa using h⟩ =
          ratPairToRat p := by
      simpa [ratPairToRat] using (Rat.num_div_den (ratPairToRat p))
    exact (ratPairRel_iff_toRat_eq _ _).2 h
  · intro q
    simp [ratPairToRat, Rat.num_div_den]


example : @recovered_33 = @_root_.rationalNumbersQuot_equiv_rat := rfl
#print axioms recovered_33
end Section03
end Chap00



end Recovery_F_eab8d18a7dbaeb28f0d0fd00
