import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part5
import ReasLib.Data.Nat.Even
import ReasLib.SetTheory.Cardinal.Basic
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6697d59700875dedf773ae3d



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

                                                                                     
                                                                                      
                               

def recovered_0 (A : Type u) (B : Type v) : Prop :=
  Nonempty (A ≃ B)

                                                                                        

theorem recovered_owner_equation_0 (A : Type u) (B : Type v) : recovered_0 (A := A) (B := B) = (Cardinal.lift.{v,u} (Cardinal.mk A) = Cardinal.lift.{u,v} (Cardinal.mk B)) := by exact propext (_root_.Cardinal.lift_mk_eq' (α := A) (β := B)).symm
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev sameCardinality (A : Type u) (B : Type v) : Prop :=
  Nonempty (A ≃ B)

                                                                                        

theorem recovered_1 {A : Type u} {B : Type v} :
    sameCardinality A B ↔
      Cardinal.lift.{v, u} (Cardinal.mk A) = Cardinal.lift.{u, v} (Cardinal.mk B) := by
  simpa [sameCardinality] using (Cardinal.lift_mk_eq' (α := A) (β := B)).symm
#print axioms recovered_1
alias «sameCardinality_iff_cardinal_eq» := recovered_1

def recovered_2 (A : Type u) : Set (Type u) :=
  {B | sameCardinality A B}

                                                                                        

example : @recovered_2 = (by first | exact @_root_.cardinalityClass | (apply _root_.cardinalityClass <;> assumption) | (intros; apply _root_.cardinalityClass <;> assumption)) := rfl
#print axioms recovered_2
abbrev cardinalityClass (A : Type u) : Set (Type u) :=
  {B | sameCardinality A B}

                                                                                        

abbrev recovered_3 (A : Type u) : Cardinal :=
  Cardinal.mk A

                                                                             
                                                                                
                                

example : @recovered_3 = (by first | exact @_root_.Cardinal.mk | (apply _root_.Cardinal.mk <;> assumption) | (intros; apply _root_.Cardinal.mk <;> assumption)) := rfl
#print axioms recovered_3
abbrev cardinality (A : Type u) : Cardinal :=
  Cardinal.mk A

                                                                             
                                                                                
                                

def recovered_4 (A : Set α) (n : ℕ) : Prop :=
  Nonempty ((Subtype A) ≃ Fin n)

                                                                                          

theorem recovered_owner_equation_4 (A : Set α) (n : ℕ) : recovered_4 (A := A) (n := n) = (Cardinal.mk (Subtype A) = n) := by exact propext (_root_.Cardinal.mk_eq_nat_iff (α := Subtype A) (n := n)).symm
#print axioms recovered_owner_equation_4
#print axioms recovered_4
abbrev elementCollectionCardEq (A : Set α) (n : ℕ) : Prop :=
  Nonempty ((Subtype A) ≃ Fin n)

                                                                                          

abbrev recovered_5 (A : Set α) : Prop :=
  ∃ n, elementCollectionCardEq (A := A) n

                                                                   

theorem recovered_owner_equation_5 (A : Set α) : recovered_5 (A := A) = (Set.Finite A) := by
  exact propext (_root_.finite_iff_exists_equiv_fin (α := Subtype A)).symm
#print axioms recovered_owner_equation_5
#print axioms recovered_5
abbrev finiteElementCollection (A : Set α) : Prop :=
  ∃ n, elementCollectionCardEq (A := A) n

                                                                   

theorem recovered_6 {A : Set α} :
    finiteElementCollection (A := A) ↔ Set.Finite A := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    refine (Set.finite_def).2 ?_
    exact ⟨Fintype.ofEquiv (Fin n) e.symm⟩
  · intro h
    classical
    rcases (Set.finite_def).1 h with ⟨inst⟩
    let _ : Fintype (Subtype A) := inst
    rcases (Finite.exists_equiv_fin (Subtype A)) with ⟨n, ⟨e⟩⟩
    exact ⟨n, ⟨e⟩⟩
#print axioms recovered_6
alias «finiteElementCollection_iff_setFinite» := recovered_6

abbrev recovered_7 (A : Set α) : Prop :=
  ¬ finiteElementCollection (A := A)

                                                                       

theorem recovered_owner_equation_7 (A : Set α) : recovered_7 (A := A) = (_root_.Set.Infinite A) := by
  apply propext
  simpa [recovered_7, finiteElementCollection, recovered_owner_equation_5] using (Set.not_finite (s := A))
#print axioms recovered_owner_equation_7
#print axioms recovered_7
abbrev infiniteElementCollection (A : Set α) : Prop :=
  ¬ finiteElementCollection (A := A)

                                                                       

theorem recovered_8 {A : Set α} :
    infiniteElementCollection (A := A) ↔ Set.Infinite A := by
  constructor
  · intro hInfColl
    change ¬ Set.Finite A
    intro hFinite
    exact hInfColl ((finiteElementCollection_iff_setFinite).2 hFinite)
  · intro hInfinite
    change ¬ Set.Finite A at hInfinite
    intro hFinColl
    exact hInfinite ((finiteElementCollection_iff_setFinite).1 hFinColl)
#print axioms recovered_8
alias «infiniteElementCollection_iff_setInfinite» := recovered_8

def recovered_9 (A : Type u) (B : Type v) : Prop :=
  ∃ f : A → B, Function.Injective f

                                                                                      

theorem recovered_owner_equation_9 (A : Type u) (B : Type v) : recovered_9 (A := A) (B := B) = (Cardinal.lift.{v,u} (Cardinal.mk A) ≤ Cardinal.lift.{u,v} (Cardinal.mk B)) := by
  apply propext
  rw [_root_.Cardinal.lift_mk_le']
  constructor
  · rintro ⟨f, hf⟩; exact ⟨⟨f, hf⟩⟩
  · rintro ⟨f⟩; exact ⟨f, f.injective⟩
#print axioms recovered_owner_equation_9
#print axioms recovered_9
abbrev cardinalLe (A : Type u) (B : Type v) : Prop :=
  ∃ f : A → B, Function.Injective f

                                                                                      

theorem recovered_10 {A : Type u} {B : Type v} :
    cardinalLe A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) ≤ Cardinal.lift.{u, v} (Cardinal.mk B) := by
  constructor
  · rintro ⟨f, hf⟩
    exact (Cardinal.lift_mk_le').2 ⟨⟨f, hf⟩⟩
  · intro h
    rcases (Cardinal.lift_mk_le').1 h with ⟨e⟩
    exact ⟨e, e.injective⟩
#print axioms recovered_10
alias «cardinalLe_iff» := recovered_10

def recovered_11 (A : Type u) (B : Type v) : Prop :=
  cardinalLe A B ∧ ¬ sameCardinality A B

                                                                         

theorem recovered_owner_equation_11 (A : Type u) (B : Type v) : recovered_11 (A := A) (B := B) = (Cardinal.lift.{v,u} (Cardinal.mk A) < Cardinal.lift.{u,v} (Cardinal.mk B)) := by
  exact propext (_root_.Cardinal.exists_injective_and_not_equiv_iff_lift_mk_lt (A := A) (B := B))
#print axioms recovered_owner_equation_11
#print axioms recovered_11
abbrev cardinalLt (A : Type u) (B : Type v) : Prop :=
  cardinalLe A B ∧ ¬ sameCardinality A B

                                                                         

theorem recovered_12 {A : Type u} {B : Type v} :
    cardinalLt A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) < Cardinal.lift.{u, v} (Cardinal.mk B) := by
  constructor
  · rintro ⟨hLe, hNe⟩
    have hLe' := (cardinalLe_iff (A := A) (B := B)).1 hLe
    have hNe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≠
          Cardinal.lift.{u, v} (Cardinal.mk B) := by
      intro hEq
      apply hNe
      exact (sameCardinality_iff_cardinal_eq (A := A) (B := B)).2 hEq
    exact lt_of_le_of_ne hLe' hNe'
  · intro hLt
    have hLe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≤
          Cardinal.lift.{u, v} (Cardinal.mk B) :=
      le_of_lt hLt
    have hNe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≠
          Cardinal.lift.{u, v} (Cardinal.mk B) :=
      ne_of_lt hLt
    refine ⟨(cardinalLe_iff (A := A) (B := B)).2 hLe', ?_⟩
    intro hSame
    apply hNe'
    exact (sameCardinality_iff_cardinal_eq (A := A) (B := B)).1 hSame
#print axioms recovered_12
alias «cardinalLt_iff» := recovered_12

def recovered_13 (A : Set α) : Prop :=
  Nonempty ((Subtype A) ≃ ℕ)


theorem recovered_owner_equation_13 (A : Set α) : recovered_13 (A := A) = (Cardinal.mk (Subtype A) = Cardinal.aleph0) := by exact propext (_root_.Cardinal.nonempty_equiv_nat_iff (A := Subtype A))
#print axioms recovered_owner_equation_13
#print axioms recovered_13
abbrev countablyInfiniteElementCollection (A : Set α) : Prop :=
  Nonempty ((Subtype A) ≃ ℕ)


theorem recovered_14 {A : Set α} :
    countablyInfiniteElementCollection (A := A) ↔ Cardinal.mk (Subtype A) = Cardinal.aleph0 := by
  constructor
  · rintro ⟨e⟩
    have e' : Subtype A ≃ ULift.{u, 0} ℕ :=
      e.trans (Equiv.ulift.symm : ℕ ≃ ULift.{u, 0} ℕ)
    have h : Cardinal.mk (Subtype A) = Cardinal.mk (ULift.{u, 0} ℕ) := Cardinal.mk_congr e'
    exact h.trans (Cardinal.mk_uLift (α := ℕ))
  · intro h
    have h' : Cardinal.mk (Subtype A) = Cardinal.mk (ULift.{u, 0} ℕ) :=
      h.trans (Cardinal.mk_uLift (α := ℕ)).symm
    have h'' :
        Cardinal.lift (Cardinal.mk (Subtype A)) =
          Cardinal.lift (Cardinal.mk (ULift.{u, 0} ℕ)) := congrArg Cardinal.lift h'
    have hEquiv : Nonempty (Subtype A ≃ ULift.{u, 0} ℕ) :=
      (Cardinal.lift_mk_eq' (α := Subtype A) (β := ULift.{u, 0} ℕ)).1 h''
    rcases hEquiv with ⟨e⟩
    exact ⟨e.trans (Equiv.ulift : ULift.{u, 0} ℕ ≃ ℕ)⟩
#print axioms recovered_14
alias «countablyInfiniteElementCollection_iff_cardinal_eq_nat» := recovered_14

def recovered_15 (A : Set α) : Prop :=
  finiteElementCollection (A := A) ∨ countablyInfiniteElementCollection (A := A)


theorem recovered_owner_equation_15 (A : Set α) : recovered_15 (A := A) = (Countable (Subtype A)) := by
  apply propext
  simpa [recovered_15, finiteElementCollection, countablyInfiniteElementCollection, recovered_owner_equation_5] using (_root_.finite_or_nonempty_equiv_nat_iff_countable (A := Subtype A))
#print axioms recovered_owner_equation_15
#print axioms recovered_15
abbrev countableElementCollection (A : Set α) : Prop :=
  finiteElementCollection (A := A) ∨ countablyInfiniteElementCollection (A := A)


def recovered_16 (A : Set α) : Prop :=
  ¬ countableElementCollection (A := A)


theorem recovered_owner_equation_16 (A : Set α) : recovered_16 (A := A) = (Uncountable (Subtype A)) := by
  apply propext
  exact (not_congr (Iff.of_eq (recovered_owner_equation_15 (A := A)))).trans (_root_.not_countable_iff (α := Subtype A))
#print axioms recovered_owner_equation_16
#print axioms recovered_16
abbrev uncountableElementCollection (A : Set α) : Prop :=
  ¬ countableElementCollection (A := A)


theorem recovered_17 {A : Set α} :
    countableElementCollection (A := A) ↔ Set.Countable A := by
  constructor
  · intro h
    rcases h with h | h
    · exact (finiteElementCollection_iff_setFinite).1 h |>.countable
    · rcases h with ⟨e⟩
      have : Countable (Subtype A) := Countable.of_equiv ℕ e.symm
      exact (Set.countable_coe_iff).1 this
  · intro h
    by_cases hfinite : Set.Finite A
    · left
      exact (finiteElementCollection_iff_setFinite).2 hfinite
    · right
      have hcount : Countable (Subtype A) := (Set.countable_coe_iff).2 h
      have hInfSet : Set.Infinite A := by
        change ¬ Set.Finite A
        exact hfinite
      have hInf : Infinite (Subtype A) := (Set.infinite_coe_iff).2 hInfSet
      classical
      let _ : Countable (Subtype A) := hcount
      let _ : Infinite (Subtype A) := hInf
      exact (nonempty_equiv_of_countable (α := Subtype A) (β := ℕ))
#print axioms recovered_17
alias «countableElementCollection_iff_setCountable» := recovered_17

theorem recovered_18 {A : Set α} :
    uncountableElementCollection (A := A) ↔ ¬ Set.Countable A := by
  simp [uncountableElementCollection, countableElementCollection_iff_setCountable]
#print axioms recovered_18
alias «uncountableElementCollection_iff_not_setCountable» := recovered_18

def recovered_19 : Set ℕ := {n | Even n}

                                                                       

example : @recovered_19 = (by first | exact @_root_.Even | (apply _root_.Even <;> assumption) | (intros; apply _root_.Even <;> assumption)) := rfl
#print axioms recovered_19
abbrev evenNaturals : Set ℕ := {n | Even n}

                                                                       

lemma recovered_20 :
    Function.Bijective
      (fun n : ℕ => (⟨2 * n, by
        change Even (2 * n)
        exact even_two_mul n⟩ : Subtype evenNaturals)) := by
  constructor
  · intro a b h
    have h' : 2 * a = 2 * b := by
      exact congrArg Subtype.val h
    exact Nat.mul_left_cancel (by decide : 0 < 2) h'
  · intro y
    rcases y with ⟨k, hk⟩
    rcases (even_iff_exists_two_mul.mp hk) with ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    rfl
#print axioms recovered_20
alias «evenNaturals_map_bijective» := recovered_20

lemma recovered_21 : Nonempty (ℕ ≃ Subtype evenNaturals) := by
  classical
  let f : ℕ → Subtype evenNaturals :=
    fun n =>
      ⟨2 * n, by
        change Even (2 * n)
        exact even_two_mul n⟩
  refine ⟨Equiv.ofBijective f ?_⟩
  simpa [f] using evenNaturals_map_bijective
#print axioms recovered_21
alias «equiv_nat_evenNaturals» := recovered_21

theorem recovered_22 :
    sameCardinality (Subtype evenNaturals) ℕ := by
  rcases equiv_nat_evenNaturals with ⟨e⟩
  exact ⟨e.symm⟩
#print axioms recovered_22
alias «evenNaturals_sameCardinality_nat» := recovered_22

theorem recovered_23 :
    countablyInfiniteElementCollection (A := (Set.univ : Set (ℕ × ℕ))) := by
  refine ⟨(Equiv.subtypeUnivEquiv (α := ℕ × ℕ) (p := (Set.univ : Set (ℕ × ℕ))) ?_).trans
    Nat.pairEquiv⟩
  intro x
  trivial
#print axioms recovered_23
alias «natProd_countablyInfinite» := recovered_23

lemma recovered_24 : Nonempty (ℚ ≃ ℕ) := by
  classical
  exact ⟨Denumerable.eqv ℚ⟩
#print axioms recovered_24
alias «rat_equiv_nat» := recovered_24

theorem recovered_25 :
    countablyInfiniteElementCollection (A := (Set.univ : Set ℚ)) := by
  rcases rat_equiv_nat with ⟨e⟩
  refine ⟨(Equiv.subtypeUnivEquiv (α := ℚ) (p := (Set.univ : Set ℚ)) ?_).trans e⟩
  intro x
  trivial
#print axioms recovered_25
alias «rationals_countablyInfinite» := recovered_25

abbrev recovered_26 (A : Set α) : Set (Set α) :=
  𝒫 A

                                                      

example : @recovered_26 = (by first | exact @_root_.Set.powerset | (apply _root_.Set.powerset <;> assumption) | (intros; apply _root_.Set.powerset <;> assumption)) := rfl
#print axioms recovered_26
abbrev powerSetElementCollection (A : Set α) : Set (Set α) :=
  𝒫 A

                                                      

theorem recovered_27 (A : Set α) :
    powerSetElementCollection (A := A) = 𝒫 A := by
  rfl
#print axioms recovered_27
alias «powerSetElementCollection_eq» := recovered_27

theorem recovered_28 {A : Set α} {B : Set α} :
    B ∈ powerSetElementCollection (A := A) ↔ B ⊆ A := by
  rfl
#print axioms recovered_28
alias «mem_powerSetElementCollection» := recovered_28

theorem recovered_29 (A : Type u) : Cardinal.mk A < Cardinal.mk (Set A) := by
  simpa [Cardinal.mk_set] using (Cardinal.cantor (Cardinal.mk A))
#print axioms recovered_29
alias «cantor_cardinal_lt» := recovered_29

theorem recovered_30 (A : Type u) (f : A → Set A) :
    ¬ Function.Surjective f := by
  simpa using (Function.cantor_surjective f)
#print axioms recovered_30
alias «no_surjection_to_powerSet» := recovered_30
end Section03
end Chap00



end Recovery_F_6697d59700875dedf773ae3d
