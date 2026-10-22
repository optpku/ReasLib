import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part4
import ReasLib.Logic.Relation
import ReasLib.NumberTheory.Rational.Quotient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eab8d18a7dbaeb28f0d0fd00



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

                                                                                      
                                                                                
                

abbrev recovered_0 (A : Set α) : Type _ :=
  Set (Subtype A × Subtype A)

                                                                                   
                  

theorem recovered_owner_equation_0 (A : Set α) : recovered_0 (A := A) = (_root_.Set (Subtype A × Subtype A)) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev BinaryRelationOn (A : Set α) : Type _ :=
  Set (Subtype A × Subtype A)

                                                                                   
                  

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

                                                                                       
                                                                                         
                                                                                         
                                                                                    

example : @recovered_1 = (by first | exact @_root_.Equiv.curry | (apply _root_.Equiv.curry <;> assumption) | (intros; apply _root_.Equiv.curry <;> assumption)) := rfl
#print axioms recovered_1
abbrev binaryRelationOn_equiv_relation (A : Set α) :
    BinaryRelationOn A ≃ (Subtype A → Subtype A → Prop) := by
  classical
  refine
    { toFun := fun R x y => (x, y) ∈ R
      invFun := fun r => {p | r p.1 p.2}
      left_inv := ?_
      right_inv := ?_ }
  · intro R; ext p; rfl
  · intro r; funext x y; rfl

                                                                                       
                                                                                         
                                                                                         
                                                                                    

def recovered_2 : Set ℕ := {x | x = 1 ∨ x = 2 ∨ x = 3}


example : @recovered_2 = (by first | exact @_root_.finiteExampleSet | (apply _root_.finiteExampleSet <;> assumption) | (intros; apply _root_.finiteExampleSet <;> assumption)) := rfl
#print axioms recovered_2
abbrev finiteExampleSet : Set ℕ := {x | x = 1 ∨ x = 2 ∨ x = 3}


def recovered_3 : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3)}


example : @recovered_3 = (by first | exact @_root_.exampleLtRelationPairs | (apply _root_.exampleLtRelationPairs <;> assumption) | (intros; apply _root_.exampleLtRelationPairs <;> assumption)) := rfl
#print axioms recovered_3
abbrev exampleLtRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3)}


def recovered_4 : Set (ℕ × ℕ) :=
  {p | p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3)}


example : @recovered_4 = (by first | exact @_root_.exampleEqRelationPairs | (apply _root_.exampleEqRelationPairs <;> assumption) | (intros; apply _root_.exampleEqRelationPairs <;> assumption)) := rfl
#print axioms recovered_4
abbrev exampleEqRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3)}


def recovered_5 : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 3) ∨ p = (3, 1)}


example : @recovered_5 = (by first | exact @_root_.daggerRelationPairs | (apply _root_.daggerRelationPairs <;> assumption) | (intros; apply _root_.daggerRelationPairs <;> assumption)) := rfl
#print axioms recovered_5
abbrev daggerRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 3) ∨ p = (3, 1)}


theorem recovered_6 :
    (1, 2) ∈ exampleLtRelationPairs ∧ (3, 1) ∉ exampleLtRelationPairs ∧
      (1, 1) ∈ exampleEqRelationPairs ∧ (3, 3) ∈ exampleEqRelationPairs ∧
        (1, 2) ∈ daggerRelationPairs ∧ (3, 1) ∈ daggerRelationPairs ∧
          (1, 3) ∉ daggerRelationPairs := by
  constructor
  · simp [exampleLtRelationPairs]
  constructor
  · simp [exampleLtRelationPairs]
  constructor
  · simp [exampleEqRelationPairs]
  constructor
  · simp [exampleEqRelationPairs]
  constructor
  · simp [daggerRelationPairs]
  constructor
  · simp [daggerRelationPairs]
  · simp [daggerRelationPairs]
#print axioms recovered_6
alias «example_relation_membership» := recovered_6

abbrev recovered_7 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Reflexive R

                                                                                  
                                      

example : @recovered_7 = (by first | exact @_root_.Reflexive | (apply _root_.Reflexive <;> assumption) | (intros; apply _root_.Reflexive <;> assumption)) := rfl
#print axioms recovered_7
abbrev ReflexiveRelationOn (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Reflexive R

                                                                                  
                                      

theorem recovered_8 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    ReflexiveRelationOn A R ↔ Reflexive R := by
  rfl
#print axioms recovered_8
alias «reflexiveRelationOn_iff» := recovered_8

abbrev recovered_9 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Symmetric R


example : @recovered_9 = (by first | exact @_root_.Symmetric | (apply _root_.Symmetric <;> assumption) | (intros; apply _root_.Symmetric <;> assumption)) := rfl
#print axioms recovered_9
abbrev SymmetricRelationOn (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Symmetric R


theorem recovered_10 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    SymmetricRelationOn A R ↔ Symmetric R := by
  rfl
#print axioms recovered_10
alias «symmetricRelationOn_iff» := recovered_10

abbrev recovered_11 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Transitive R


example : @recovered_11 = (by first | exact @_root_.Transitive | (apply _root_.Transitive <;> assumption) | (intros; apply _root_.Transitive <;> assumption)) := rfl
#print axioms recovered_11
abbrev TransitiveRelationOn (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  Transitive R


theorem recovered_12 (A : Set α) (R : Subtype A → Subtype A → Prop) :
    TransitiveRelationOn A R ↔ Transitive R := by
  rfl
#print axioms recovered_12
alias «transitiveRelationOn_iff» := recovered_12

abbrev recovered_13 (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  ReflexiveRelationOn A R ∧ SymmetricRelationOn A R ∧ TransitiveRelationOn A R

                                                                                 
                                          

theorem recovered_owner_equation_13 (A : Set α) (R : Subtype A → Subtype A → Prop) : recovered_13 (A := A) (R := R) = (_root_.Equivalence R) := by
  apply propext
  constructor
  · rintro ⟨hr, hs, ht⟩; exact ⟨hr, @hs, @ht⟩
  · intro h; exact ⟨h.refl, @h.symm, @h.trans⟩
#print axioms recovered_owner_equation_13
#print axioms recovered_13
abbrev equivalenceRelationOn (A : Set α) (R : Subtype A → Subtype A → Prop) : Prop :=
  ReflexiveRelationOn A R ∧ SymmetricRelationOn A R ∧ TransitiveRelationOn A R

                                                                                 
                                          

theorem recovered_14 (A : Set α)
    (R : Subtype A → Subtype A → Prop) :
    equivalenceRelationOn A R ↔ Equivalence R := by
  constructor
  · rintro ⟨hR, hS, hT⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hR
    · intro x y hxy
      exact hS hxy
    · intro x y z hxy hyz
      exact hT hxy hyz
  · intro h
    constructor
    · exact h.refl
    · constructor
      · intro x y hxy
        exact h.symm hxy
      · intro x y z hxy hyz
        exact h.trans hxy hyz
#print axioms recovered_14
alias «equivalenceRelationOn_iff_equivalence» := recovered_14

def recovered_15 : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 < y.1


example : @recovered_15 = (by first | exact @_root_.exampleRelationLtOnA | (apply _root_.exampleRelationLtOnA <;> assumption) | (intros; apply _root_.exampleRelationLtOnA <;> assumption)) := rfl
#print axioms recovered_15
abbrev exampleRelationLtOnA : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 < y.1


def recovered_16 : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 ≤ y.1


example : @recovered_16 = (by first | exact @_root_.exampleRelationLeOnA | (apply _root_.exampleRelationLeOnA <;> assumption) | (intros; apply _root_.exampleRelationLeOnA <;> assumption)) := rfl
#print axioms recovered_16
abbrev exampleRelationLeOnA : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 ≤ y.1


def recovered_17 (x y : Subtype finiteExampleSet) : Prop :=
  (x.1 ≤ 2 ∧ y.1 ≤ 2) ∨ (x.1 = 3 ∧ y.1 = 3)

                                                                        

example : @recovered_17 = (by first | exact @_root_.exampleStarRelation | (apply _root_.exampleStarRelation <;> assumption) | (intros; apply _root_.exampleStarRelation <;> assumption)) := rfl
#print axioms recovered_17
abbrev exampleStarRelation (x y : Subtype finiteExampleSet) : Prop :=
  (x.1 ≤ 2 ∧ y.1 ≤ 2) ∨ (x.1 = 3 ∧ y.1 = 3)

                                                                        

lemma recovered_18 (x : Subtype finiteExampleSet) :
    x.1 ≤ 2 ∨ x.1 = 3 := by
  rcases x.property with hx | hx | hx
  · left; nlinarith [hx]
  · left; nlinarith [hx]
  · right; exact hx
#print axioms recovered_18
alias «finiteExampleSet_le2_or_eq3» := recovered_18

theorem recovered_19 :
    Transitive exampleRelationLtOnA ∧ ¬ Reflexive exampleRelationLtOnA ∧
      ¬ Symmetric exampleRelationLtOnA := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxy hyz
    exact lt_trans hxy hyz
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h1 := h ⟨1, h1mem⟩
    exact (lt_irrefl _ h1)
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h2mem : finiteExampleSet 2 := by
      right; left; rfl
    have h12 :
        exampleRelationLtOnA ⟨1, h1mem⟩ ⟨2, h2mem⟩ := by
      simp [exampleRelationLtOnA]
    have h21 : (2 : ℕ) < 1 := h h12
    have : ¬ (2 : ℕ) < 1 := by decide
    exact this h21
#print axioms recovered_19
alias «exampleRelationLt_properties» := recovered_19

theorem recovered_20 :
    Reflexive exampleRelationLeOnA ∧ Transitive exampleRelationLeOnA ∧
      ¬ Symmetric exampleRelationLeOnA := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [exampleRelationLeOnA]
  · intro x y z hxy hyz
    exact le_trans hxy hyz
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h2mem : finiteExampleSet 2 := by
      right; left; rfl
    have h12 :
        exampleRelationLeOnA ⟨1, h1mem⟩ ⟨2, h2mem⟩ := by
      simp [exampleRelationLeOnA]
    have h21 : (2 : ℕ) ≤ 1 := h h12
    have : ¬ (2 : ℕ) ≤ 1 := by decide
    exact this h21
#print axioms recovered_20
alias «exampleRelationLe_properties» := recovered_20

theorem recovered_21 : Equivalence exampleStarRelation := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases finiteExampleSet_le2_or_eq3 x with hx | hx
    · left; exact ⟨hx, hx⟩
    · right; exact ⟨hx, hx⟩
  · intro x y hxy
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨hy, hx⟩
    · right; exact ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with ⟨hx2, hy2⟩ | ⟨hx3, hy3⟩
    · rcases hyz with ⟨hy2', hz2⟩ | ⟨hy3', hz3⟩
      · left; exact ⟨hx2, hz2⟩
      · have : False := by
          have hnot : ¬ (3 : ℕ) ≤ 2 := by decide
          exact hnot (by simp [hy3'] at hy2)
        exact this.elim
    · rcases hyz with ⟨hy2', hz2⟩ | ⟨hy3', hz3⟩
      · have : False := by
          have hnot : ¬ (3 : ℕ) ≤ 2 := by decide
          exact hnot (by simp [hy3] at hy2')
        exact this.elim
      · right; exact ⟨hx3, hz3⟩
#print axioms recovered_21
alias «exampleStarRelation_equivalence» := recovered_21

def recovered_22 (A : Set α) (R : Subtype A → Subtype A → Prop) (a : Subtype A) :
    Set (Subtype A) :=
  {x | R a x}

                                                                                          
                                       

theorem recovered_owner_equation_22 (A : Set α) (R : Subtype A → Subtype A → Prop) (a : Subtype A) : recovered_22 (A := A) (R := R) (a := a) = (_root_.setOf (fun x : Subtype A => R a x)) := by rfl
#print axioms recovered_owner_equation_22
#print axioms recovered_22
abbrev equivalenceClass (A : Set α) (R : Subtype A → Subtype A → Prop) (a : Subtype A) :
    Set (Subtype A) :=
  {x | R a x}

                                                                                          
                                       

theorem recovered_23 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a : Subtype A) :
    equivalenceClass A R a =
      {x : Subtype A | ({ r := R, iseqv := hR } : Setoid (Subtype A)).r a x} := by
  rfl
#print axioms recovered_23
alias «equivalenceClass_eq_setoid_r» := recovered_23

theorem recovered_24 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a : Subtype A) :
    a ∈ equivalenceClass A R a ∧
      ∀ b : Subtype A,
        a ∈ equivalenceClass A R b → equivalenceClass A R b = equivalenceClass A R a := by
  constructor
  · exact hR.refl a
  · intro b hab
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hba : R a b := hR.symm hab
      exact hR.trans hba hx
    · intro hx
      exact hR.trans hab hx
#print axioms recovered_24
alias «equivalenceClass_unique» := recovered_24

theorem recovered_25 (A : Set α) (R : Subtype A → Subtype A → Prop)
    (hR : Equivalence R) (a b : Subtype A) :
    R a b ↔ equivalenceClass A R a = equivalenceClass A R b := by
  constructor
  · intro h
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hba : R b a := hR.symm h
      exact hR.trans hba hx
    · intro hx
      exact hR.trans h hx
  · intro h
    have ha : a ∈ equivalenceClass A R a := hR.refl a
    have : a ∈ equivalenceClass A R b := by simpa [h] using ha
    exact hR.symm this
#print axioms recovered_25
alias «related_iff_equivalenceClass_eq» := recovered_25

def recovered_26 : Type :=
  {p : ℤ × ℕ // 0 < p.2}


example : @recovered_26 = (by first | exact @_root_.ReasLib.RatPair | (apply _root_.ReasLib.RatPair <;> assumption) | (intros; apply _root_.ReasLib.RatPair <;> assumption)) := rfl
#print axioms recovered_26
abbrev RatPair : Type :=
  {p : ℤ × ℕ // 0 < p.2}


def recovered_27 (p q : RatPair) : Prop :=
  p.1.1 * (q.1.2 : ℤ) = q.1.1 * (p.1.2 : ℤ)

                                                                                 

example : @recovered_27 = (by first | exact @_root_.ReasLib.RatPair.Rel | (apply _root_.ReasLib.RatPair.Rel <;> assumption) | (intros; apply _root_.ReasLib.RatPair.Rel <;> assumption)) := rfl
#print axioms recovered_27
abbrev ratPairRel (p q : RatPair) : Prop :=
  p.1.1 * (q.1.2 : ℤ) = q.1.1 * (p.1.2 : ℤ)

                                                                                 

theorem recovered_28 : Equivalence ratPairRel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    dsimp [ratPairRel]
  · intro p q h
    simpa [ratPairRel] using Eq.symm h
  · intro p q r h1 h2
    dsimp [ratPairRel] at h1 h2 ⊢
    have h1' := congrArg (fun t => t * (r.1.2 : ℤ)) h1
    have h2' := congrArg (fun t => t * (p.1.2 : ℤ)) h2
    have h2'' : q.1.1 * (p.1.2 : ℤ) * (r.1.2 : ℤ) =
        r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2'
    have h : p.1.1 * (q.1.2 : ℤ) * (r.1.2 : ℤ) =
        r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := by
      calc
        p.1.1 * (q.1.2 : ℤ) * (r.1.2 : ℤ) =
            q.1.1 * (p.1.2 : ℤ) * (r.1.2 : ℤ) := h1'
        _ = r.1.1 * (q.1.2 : ℤ) * (p.1.2 : ℤ) := h2''
    have hq : (q.1.2 : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    exact mul_left_cancel₀ hq (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
#print axioms recovered_28
alias «ratPairRel_equivalence» := recovered_28

def recovered_29 : Setoid RatPair :=
  { r := ratPairRel
    iseqv := ratPairRel_equivalence }

                                                                                               
                        

example : @recovered_29 = (by first | exact @_root_.ReasLib.RatPair.setoid | (apply _root_.ReasLib.RatPair.setoid <;> assumption) | (intros; apply _root_.ReasLib.RatPair.setoid <;> assumption)) := rfl
#print axioms recovered_29
abbrev ratPairSetoid : Setoid RatPair :=
  { r := ratPairRel
    iseqv := ratPairRel_equivalence }

                                                                                               
                        

abbrev recovered_30 : Type :=
  Quot ratPairSetoid

                                                                   

example : @recovered_30 = (by first | exact @_root_.ReasLib.RatPair.Quotient | (apply _root_.ReasLib.RatPair.Quotient <;> assumption) | (intros; apply _root_.ReasLib.RatPair.Quotient <;> assumption)) := rfl
#print axioms recovered_30
abbrev rationalNumbersQuot : Type :=
  Quot ratPairSetoid

                                                                   

def recovered_31 (p : RatPair) : ℚ :=
  (p.1.1 : ℚ) / (p.1.2 : ℚ)

                                                                                     

example : @recovered_31 = (by first | exact @_root_.ReasLib.RatPair.toRat | (apply _root_.ReasLib.RatPair.toRat <;> assumption) | (intros; apply _root_.ReasLib.RatPair.toRat <;> assumption)) := rfl
#print axioms recovered_31
abbrev ratPairToRat (p : RatPair) : ℚ :=
  (p.1.1 : ℚ) / (p.1.2 : ℚ)

                                                                                     

lemma recovered_32 (p q : RatPair) :
    ratPairRel p q ↔ ratPairToRat p = ratPairToRat q := by
  constructor
  · intro h
    have hp : (p.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt p.2)
    have hq : (q.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    have h' : (p.1.1 : ℚ) * q.1.2 = (q.1.1 : ℚ) * p.1.2 := by
      exact_mod_cast h
    dsimp [ratPairToRat]
    field_simp [hp, hq]
    simpa [mul_comm] using h'
  · intro h
    have hp : (p.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt p.2)
    have hq : (q.1.2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt q.2)
    dsimp [ratPairToRat] at h
    field_simp [hp, hq] at h
    norm_cast at h
    simpa [ratPairRel, mul_comm] using h
#print axioms recovered_32
alias «ratPairRel_iff_toRat_eq» := recovered_32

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


example : @recovered_33 = (by first | exact @_root_.ReasLib.RatPair.quotientEquivRat | (apply _root_.ReasLib.RatPair.quotientEquivRat <;> assumption) | (intros; apply _root_.ReasLib.RatPair.quotientEquivRat <;> assumption)) := rfl
#print axioms recovered_33
noncomputable abbrev rationalNumbersQuot_equiv_rat : rationalNumbersQuot ≃ ℚ := by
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

end Section03
end Chap00



end Recovery_F_eab8d18a7dbaeb28f0d0fd00
