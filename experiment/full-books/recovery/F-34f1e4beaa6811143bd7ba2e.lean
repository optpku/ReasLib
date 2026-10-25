import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section03
import ReasLib.Topology.Neighborhood
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_34f1e4beaa6811143bd7ba2e



section Chap01
section Section03

variable {X : Type*} [MetricSpace X]

                                                                                  
                                                                                  
                                                                                  
                                                                                   
                                                                                   
                                                                                             

abbrev recovered_0 (Y : Set X) := {x : X // Y x}

                                                                             
                                                     

example : @recovered_0 = (by first | exact @_root_.Subtype | (apply _root_.Subtype <;> assumption) | (intros; apply _root_.Subtype <;> assumption)) := rfl
#print axioms recovered_0
abbrev inducedMetricSubspace (Y : Set X) := {x : X // Y x}

                                                                             
                                                     

def recovered_1 (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsOpen (Set.preimage (Subtype.val : {x // Y x} -> X) E))

                                                                                 
                                                     

theorem recovered_owner_equation_1 (Y E : Set X) : recovered_1 (Y := Y) (E := E) = (_root_.IsRelOpen Y E) := by rfl
#print axioms recovered_owner_equation_1
#print axioms recovered_1
abbrev IsRelOpen (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsOpen (Set.preimage (Subtype.val : {x // Y x} -> X) E))

                                                                                 
                                                     

def recovered_2 (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsClosed (Set.preimage (Subtype.val : {x // Y x} -> X) E))


theorem recovered_owner_equation_2 (Y E : Set X) : recovered_2 (Y := Y) (E := E) = (_root_.IsRelClosed Y E) := by rfl
#print axioms recovered_owner_equation_2
#print axioms recovered_2
abbrev IsRelClosed (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsClosed (Set.preimage (Subtype.val : {x // Y x} -> X) E))

omit [MetricSpace X] in
                                                                               
                                                          

lemma recovered_3 {Y V : Set X} :
    Set.preimage (Subtype.val : {x // Y x} → X) (Set.inter V Y) =
      Set.preimage (Subtype.val : {x // Y x} → X) V := by
  exact Subtype.preimage_coe_inter_self (s := Y) (t := V)

#print axioms recovered_3
alias «helperForProposition_1_18_preimage_inter_eq» := recovered_3
omit [MetricSpace X] in
                                                                                   

lemma recovered_4 {Y E V : Set X}
    (hEY : E ⊆ Y)
    (hpre :
      Set.preimage (Subtype.val : {x // Y x} → X) V =
        Set.preimage (Subtype.val : {x // Y x} → X) E) :
    E = Set.inter V Y := by
  have hcap : Y ∩ V = Y ∩ E :=
    (Subtype.preimage_coe_eq_preimage_coe_iff).mp hpre
  calc
    E = Y ∩ E := (Set.inter_eq_right.mpr hEY).symm
    _ = Y ∩ V := hcap.symm
    _ = V ∩ Y := Set.inter_comm Y V

#print axioms recovered_4
alias «helperForProposition_1_18_eq_inter_of_preimage_eq» := recovered_4

theorem recovered_5 {Y E : Set X} :
    (IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y) ∧
      (IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y) := by
  first
  | exact _root_.relOpen_relClosed_iff_eq_inter
  | exact _root_.relOpen_relClosed_iff_eq_inter (Y := Y) (E := E)
  | solve | apply _root_.relOpen_relClosed_iff_eq_inter <;> assumption
  | solve | symm; apply _root_.relOpen_relClosed_iff_eq_inter <;> assumption

#print axioms recovered_5
alias «relOpen_relClosed_iff_eq_inter» := recovered_5

lemma recovered_6 {Y E : Set X} :
    IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y := by
  first
  | exact _root_.isRelOpen_iff_eq_inter
  | exact _root_.isRelOpen_iff_eq_inter (Y := Y) (E := E)
  | solve | apply _root_.isRelOpen_iff_eq_inter <;> assumption
  | solve | symm; apply _root_.isRelOpen_iff_eq_inter <;> assumption

#print axioms recovered_6
alias «isRelOpen_iff_eq_inter» := recovered_6

lemma recovered_7 {Y E : Set X} :
    IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y := by
  first
  | exact _root_.isRelClosed_iff_eq_inter
  | exact _root_.isRelClosed_iff_eq_inter (Y := Y) (E := E)
  | solve | apply _root_.isRelClosed_iff_eq_inter <;> assumption
  | solve | symm; apply _root_.isRelClosed_iff_eq_inter <;> assumption

#print axioms recovered_7
alias «isRelClosed_iff_eq_inter» := recovered_7
end Section03
end Chap01



end Recovery_F_34f1e4beaa6811143bd7ba2e
