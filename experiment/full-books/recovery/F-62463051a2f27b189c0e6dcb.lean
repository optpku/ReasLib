import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section05
import ReasLib.Analysis.Order.LiminfLimsup
import ReasLib.Topology.Cocountable
import ReasLib.Topology.Neighborhood
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_62463051a2f27b189c0e6dcb



section Chap02
section Section05

universe u

                                                                                                    
                                                                                                       
                                                                                             
                                                                                                      
                                

abbrev recovered_0 : Type (u + 1) :=
  Σ X : Type u, TopologicalSpace X

                                                                                                 
               

example : @recovered_0 = (by first | exact @_root_.TopologicalSpacePair | (apply _root_.TopologicalSpacePair <;> assumption) | (intros; apply _root_.TopologicalSpacePair <;> assumption)) := rfl
#print axioms recovered_0
abbrev TopologicalSpacePair : Type (u + 1) :=
  Σ X : Type u, TopologicalSpace X

                                                                                                 
               

def recovered_1 {X : Type u} [TopologicalSpace X] (x : X) (U : Set X) : Prop :=
  IsOpen U ∧ x ∈ U

                                                                                                
                                                                                                  
                                                                                                 
                    

example : @recovered_1 = (by first | exact @_root_.IsNeighborhood | (apply _root_.IsNeighborhood <;> assumption) | (intros; apply _root_.IsNeighborhood <;> assumption)) := rfl
#print axioms recovered_1
abbrev IsNeighborhood {X : Type u} [TopologicalSpace X] (x : X) (U : Set X) : Prop :=
  IsOpen U ∧ x ∈ U

                                                                                                
                                                                                                  
                                                                                                 
                    

def recovered_2 {X : Type u} [TopologicalSpace X] (m : ℤ) (xseq : ℤ → X) (x : X) :
    Prop :=
  ∀ V : Set X, IsNeighborhood x V → ∃ N ≥ m, ∀ n ≥ N, xseq n ∈ V

                                                                                       
                                                                                                
                                                                                              
                                                                                                 
                                                                                                 
                         

example : @recovered_2 = (by first | exact @_root_.TopologicalConvergesFrom | (apply _root_.TopologicalConvergesFrom <;> assumption) | (intros; apply _root_.TopologicalConvergesFrom <;> assumption)) := rfl
#print axioms recovered_2
abbrev TopologicalConvergesFrom {X : Type u} [TopologicalSpace X] (m : ℤ) (xseq : ℤ → X) (x : X) :
    Prop :=
  ∀ V : Set X, IsNeighborhood x V → ∃ N ≥ m, ∀ n ≥ N, xseq n ∈ V

                                                                                       
                                                                                                
                                                                                              
                                                                                                 
                                                                                                 
                         

def recovered_3 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ⊆ E

                                                                                 

example : @recovered_3 = (by first | exact @_root_.IsInteriorPointTopological | (apply _root_.IsInteriorPointTopological <;> assumption) | (intros; apply _root_.IsInteriorPointTopological <;> assumption)) := rfl
#print axioms recovered_3
abbrev IsInteriorPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ⊆ E

                                                                                 

def recovered_4 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ∩ E = ∅

                                                                                 

example : @recovered_4 = (by first | exact @_root_.IsExteriorPointTopological | (apply _root_.IsExteriorPointTopological <;> assumption) | (intros; apply _root_.IsExteriorPointTopological <;> assumption)) := rfl
#print axioms recovered_4
abbrev IsExteriorPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ∩ E = ∅

                                                                                 

def recovered_5 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ¬ IsInteriorPointTopological E x0 ∧ ¬ IsExteriorPointTopological E x0

                                                                                                     
  

example : @recovered_5 = (by first | exact @_root_.IsBoundaryPointTopological | (apply _root_.IsBoundaryPointTopological <;> assumption) | (intros; apply _root_.IsBoundaryPointTopological <;> assumption)) := rfl
#print axioms recovered_5
abbrev IsBoundaryPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ¬ IsInteriorPointTopological E x0 ∧ ¬ IsExteriorPointTopological E x0

                                                                                                     
  

def recovered_6 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∀ V : Set X, (∃ U : Set X, IsNeighborhood x0 U ∧ U ⊆ V) → (V ∩ E).Nonempty

                                                                                                 
                                                                                                  
                                                                                                
                                                                                               

example : @recovered_6 = (by first | exact @_root_.IsAdherentPointTopological | (apply _root_.IsAdherentPointTopological <;> assumption) | (intros; apply _root_.IsAdherentPointTopological <;> assumption)) := rfl
#print axioms recovered_6
abbrev IsAdherentPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∀ V : Set X, (∃ U : Set X, IsNeighborhood x0 U ∧ U ⊆ V) → (V ∩ E).Nonempty

                                                                                                 
                                                                                                  
                                                                                                
                                                                                               

def recovered_7 {X : Type u} [TopologicalSpace X] (E : Set X) : Set X :=
  {x | IsAdherentPointTopological E x}

                                                                                               
                                                     

example : @recovered_7 = (by first | exact @_root_.closureSetTopological | (apply _root_.closureSetTopological <;> assumption) | (intros; apply _root_.closureSetTopological <;> assumption)) := rfl
#print axioms recovered_7
abbrev closureSetTopological {X : Type u} [TopologicalSpace X] (E : Set X) : Set X :=
  {x | IsAdherentPointTopological E x}

                                                                                               
                                                     

abbrev recovered_8 {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  IsClosed K

                                                                                                
                                                                                             
                                                         

example {X : Type u} [TopologicalSpace X] (K : Set X) : recovered_8 (X := X) (K := K) = (IsClosed K) := rfl
#print axioms recovered_8
abbrev IsClosedTopological {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  IsClosed K

                                                                                                
                                                                                             
                                                         

def recovered_9 {X : Type u} [TopologicalSpace X] (Y : Set X) : Set (Set X) :=
  {U : Set X | ∃ V : Set X, IsOpen V ∧ U = V ∩ Y}

                                                                                               
                                                                                       
                                                                                          
                                                                              

example : @recovered_9 = (by first | exact @_root_.relativeTopology | (apply _root_.relativeTopology <;> assumption) | (intros; apply _root_.relativeTopology <;> assumption)) := rfl
#print axioms recovered_9
abbrev relativeTopology {X : Type u} [TopologicalSpace X] (Y : Set X) : Set (Set X) :=
  {U : Set X | ∃ V : Set X, IsOpen V ∧ U = V ∩ Y}

                                                                                               
                                                                                       
                                                                                          
                                                                              

def recovered_10 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) : Prop :=
  ∀ V : Set Y, IsNeighborhood (f x0) V → ∃ U : Set X, IsNeighborhood x0 U ∧ f '' U ⊆ V

                                                                   

example : @recovered_10 = (by first | exact @_root_.IsContinuousAtTopological | (apply _root_.IsContinuousAtTopological <;> assumption) | (intros; apply _root_.IsContinuousAtTopological <;> assumption)) := rfl
#print axioms recovered_10
abbrev IsContinuousAtTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) : Prop :=
  ∀ V : Set Y, IsNeighborhood (f x0) V → ∃ U : Set X, IsNeighborhood x0 U ∧ f '' U ⊆ V

                                                                   

def recovered_11 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAtTopological f x

                                                                                                  
                                                                                          
                                                                              

example : @recovered_11 = (by first | exact @_root_.IsContinuousTopological | (apply _root_.IsContinuousTopological <;> assumption) | (intros; apply _root_.IsContinuousTopological <;> assumption)) := rfl
#print axioms recovered_11
abbrev IsContinuousTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAtTopological f x

                                                                                                  
                                                                                          
                                                                              

abbrev recovered_12 {X : Type u} [TopologicalSpace X] (Y : Set X) : Prop :=
  IsCompact Y

                                                                       

example {X : Type u} [TopologicalSpace X] (Y : Set X) : recovered_12 (X := X) (Y := Y) = (IsCompact Y) := rfl
#print axioms recovered_12
abbrev IsCompactTopological {X : Type u} [TopologicalSpace X] (Y : Set X) : Prop :=
  IsCompact Y

                                                                       

abbrev recovered_13 {X : Type u} [TopologicalSpace X] : Prop :=
  IsCompactTopological (Set.univ : Set X)

                                                                                              
                                                                                               

example {X : Type u} [TopologicalSpace X] : recovered_13 (X := X) = (IsCompactTopological (Set.univ : Set X)) := rfl
#print axioms recovered_13
abbrev IsCompactSpaceTopological {X : Type u} [TopologicalSpace X] : Prop :=
  IsCompactTopological (Set.univ : Set X)

                                                                                              
                                                                                               

abbrev recovered_14 (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X

                                                                                                  
                                                                                      
                                                                                                
                                                                      

example (X : Type u) [TopologicalSpace X] : recovered_14 (X := X) = (T2Space X) := rfl
#print axioms recovered_14
abbrev IsHausdorffTopological (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X

                                                                                                  
                                                                                      
                                                                                                
                                                                      

abbrev recovered_15 (X : Type u) [LinearOrder X] : TopologicalSpace X :=
  Preorder.topology X

                                                                    
                                                                                               
                                                                                            
           

example (X : Type u) [LinearOrder X] : recovered_15 (X := X) = (Preorder.topology X) := rfl
#print axioms recovered_15
abbrev orderTopology (X : Type u) [LinearOrder X] : TopologicalSpace X :=
  Preorder.topology X

                                                                    
                                                                                               
                                                                                            
           

abbrev recovered_16 (X : Type u) : TopologicalSpace X :=
  TopologicalSpace.cofinite

                                                                               

example (X : Type u) : recovered_16 (X := X) = (TopologicalSpace.cofinite) := rfl
#print axioms recovered_16
abbrev cofiniteTopology (X : Type u) : TopologicalSpace X :=
  TopologicalSpace.cofinite

                                                                               

def recovered_17 (X : Type u) (E : Set X) : Prop :=
  E = ∅ ∨ (Set.univ \ E).Countable

                                           

example : @recovered_17 = (by first | exact @_root_.IsCocountableOpen | (apply _root_.IsCocountableOpen <;> assumption) | (intros; apply _root_.IsCocountableOpen <;> assumption)) := rfl
#print axioms recovered_17
abbrev IsCocountableOpen (X : Type u) (E : Set X) : Prop :=
  E = ∅ ∨ (Set.univ \ E).Countable

                                           

lemma recovered_18 (X : Type u) : IsCocountableOpen X (Set.univ : Set X) := by
  first
  | exact _root_.cocountable_isOpen_univ
  | exact _root_.cocountable_isOpen_univ (X := X)
  | solve | apply _root_.cocountable_isOpen_univ <;> assumption
  | solve | symm; apply _root_.cocountable_isOpen_univ <;> assumption

#print axioms recovered_18
alias «cocountable_isOpen_univ» := recovered_18

lemma recovered_19 (X : Type u) (s t : Set X) :
    IsCocountableOpen X s → IsCocountableOpen X t → IsCocountableOpen X (s ∩ t) := by
  first
  | exact _root_.cocountable_isOpen_inter
  | exact _root_.cocountable_isOpen_inter (X := X) (s := s) (t := t)
  | solve | apply _root_.cocountable_isOpen_inter <;> assumption
  | solve | symm; apply _root_.cocountable_isOpen_inter <;> assumption

#print axioms recovered_19
alias «cocountable_isOpen_inter» := recovered_19

lemma recovered_20 (X : Type u) (S : Set (Set X)) :
    (∀ t ∈ S, IsCocountableOpen X t) → IsCocountableOpen X (⋃₀ S) := by
  first
  | exact _root_.cocountable_isOpen_sUnion
  | exact _root_.cocountable_isOpen_sUnion (X := X) (S := S)
  | solve | apply _root_.cocountable_isOpen_sUnion <;> assumption
  | solve | symm; apply _root_.cocountable_isOpen_sUnion <;> assumption

#print axioms recovered_20
alias «cocountable_isOpen_sUnion» := recovered_20

@[reducible] def recovered_21 (X : Type u) : TopologicalSpace X :=
  { IsOpen := IsCocountableOpen X
    isOpen_univ := cocountable_isOpen_univ X
    isOpen_inter := cocountable_isOpen_inter X
    isOpen_sUnion := cocountable_isOpen_sUnion X }

                                                                                          
                       

example : @recovered_21 = (by first | exact @_root_.cocountableTopology | (apply _root_.cocountableTopology <;> assumption) | (intros; apply _root_.cocountableTopology <;> assumption)) := rfl
#print axioms recovered_21
abbrev cocountableTopology (X : Type u) : TopologicalSpace X :=
  { IsOpen := IsCocountableOpen X
    isOpen_univ := cocountable_isOpen_univ X
    isOpen_inter := cocountable_isOpen_inter X
    isOpen_sUnion := cocountable_isOpen_sUnion X }

                                                                                          
                       

theorem recovered_22 {X : Type u} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    IsNeighborhood x (Metric.ball x r) := by
  first
  | exact _root_.metric_ball_isNeighborhood
  | exact _root_.metric_ball_isNeighborhood (X := X) (x := x) (r := r) (hr := hr)
  | solve | apply _root_.metric_ball_isNeighborhood <;> assumption
  | solve | symm; apply _root_.metric_ball_isNeighborhood <;> assumption

#print axioms recovered_22
alias «metric_ball_isNeighborhood» := recovered_22

theorem recovered_23
    (x : ℕ → ℝ) :
    (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊤ : EReal)) ↔
        Filter.liminf (fun n => (x n : EReal)) Filter.atTop = (⊤ : EReal)) ∧
      (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊥ : EReal)) ↔
        Filter.limsup (fun n => (x n : EReal)) Filter.atTop = (⊥ : EReal)) := by
  first
  | exact _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot
  | exact _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot (x := x)
  | solve | apply _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot <;> assumption
  | solve | symm; apply _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot <;> assumption

#print axioms recovered_23
alias «tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot» := recovered_23

theorem recovered_24 (X : Type u) :
    ∃ T : TopologicalSpace X, ∀ U : Set X, @IsOpen X T U ↔ U = ∅ ∨ U = Set.univ := by
  first
  | exact _root_.exists_topology_only_empty_univ
  | exact _root_.exists_topology_only_empty_univ (X := X)
  | solve | apply _root_.exists_topology_only_empty_univ <;> assumption
  | solve | symm; apply _root_.exists_topology_only_empty_univ <;> assumption

#print axioms recovered_24
alias «exists_topology_only_empty_univ» := recovered_24

abbrev recovered_25 (X : Type u) [TopologicalSpace X] : Prop :=
  FirstCountableTopology X


example (X : Type u) [TopologicalSpace X] : recovered_25 (X := X) = (FirstCountableTopology X) := rfl
#print axioms recovered_25
abbrev IsFirstCountableTopological (X : Type u) [TopologicalSpace X] : Prop :=
  FirstCountableTopology X

end Section05
end Chap02



end Recovery_F_62463051a2f27b189c0e6dcb
