import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section04
import Analysis2_Tao_2022.Chap01.section01_part1
import ReasLib.Order.OrdConnected
import ReasLib.Topology.Connected
import ReasLib.Topology.Connected.Order
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5359ce2ba94c5319050e077




section Chap02
section Section04

                                                                                                 
               

def recovered_0 (X : Type*) [MetricSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ

                                                                                                 
                                                                                                 
                                                                                              
                                                                                              
                                               

example : @recovered_0 = (by first | exact @_root_.IsDisconnectedMetricSpace | (apply _root_.IsDisconnectedMetricSpace <;> assumption) | (intros; apply _root_.IsDisconnectedMetricSpace <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsDisconnectedMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ

                                                                                                 
                                                                                                 
                                                                                              
                                                                                              
                                               

def recovered_1 (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ ¬ IsDisconnectedMetricSpace X

                                                                                              
                                                                                              
                                                     

example : @recovered_1 = (by first | exact @_root_.TaoIsConnectedMetricSpace | (apply _root_.TaoIsConnectedMetricSpace <;> assumption) | (intros; apply _root_.TaoIsConnectedMetricSpace <;> assumption)) := rfl
#print axioms recovered_1
abbrev TaoIsConnectedMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ ¬ IsDisconnectedMetricSpace X

                                                                                              
                                                                                              
                                                     

def recovered_2 (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  TaoIsConnectedMetricSpace (Subtype Y)

                                                                                               
         

example : @recovered_2 = (by first | exact @_root_.TaoIsConnectedSubset | (apply _root_.TaoIsConnectedSubset <;> assumption) | (intros; apply _root_.TaoIsConnectedSubset <;> assumption)) := rfl
#print axioms recovered_2
abbrev TaoIsConnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  TaoIsConnectedMetricSpace (Subtype Y)

                                                                                               
         

def recovered_3 (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  IsDisconnectedMetricSpace (Subtype Y)

                                                                                                  

example : @recovered_3 = (by first | exact @_root_.IsDisconnectedSubset | (apply _root_.IsDisconnectedSubset <;> assumption) | (intros; apply _root_.IsDisconnectedSubset <;> assumption)) := rfl
#print axioms recovered_3
abbrev IsDisconnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  IsDisconnectedMetricSpace (Subtype Y)

                                                                                                  

lemma recovered_4
    (Y : Type*) [MetricSpace Y] :
    IsDisconnectedMetricSpace Y ↔ ¬ IsPreconnected (Set.univ : Set Y) := by
  first
  | exact _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ
  | exact _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ (Y := Y)
  | solve | apply _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ <;> assumption
  | solve | symm; apply _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ <;> assumption

#print axioms recovered_4
alias «helperForTheorem_2_8_isDisconnectedMetricSpace_iff_not_isPreconnected_univ» := recovered_4

lemma recovered_5
    (Y : Type*) [MetricSpace Y] :
    TaoIsConnectedMetricSpace Y ↔ IsConnected (Set.univ : Set Y) := by
  first
  | exact _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ
  | exact _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := Y)
  | solve | apply _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ <;> assumption
  | solve | symm; apply _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ <;> assumption

#print axioms recovered_5
alias «helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ» := recovered_5

lemma recovered_6 (X : Set Real) :
    TaoIsConnectedSubset Real X ↔ IsConnected X := by
  constructor
  · intro hconn
    have hconn' : IsConnected (Set.univ : Set (Subtype X)) :=
      (helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := Subtype X)).1 hconn
    have hcs : ConnectedSpace X :=
      (connectedSpace_iff_univ (α := X)).2 hconn'
    exact (isConnected_iff_connectedSpace (s := X)).2 hcs
  · intro hconn
    have hcs : ConnectedSpace X :=
      (isConnected_iff_connectedSpace (s := X)).1 hconn
    have hconn' : IsConnected (Set.univ : Set (Subtype X)) :=
      (connectedSpace_iff_univ (α := X)).1 hcs
    exact
      (helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ (Y := Subtype X)).2 hconn'
#print axioms recovered_6
alias «helperForTheorem_2_8_isConnectedSubset_real_iff_isConnected» := recovered_6

lemma recovered_7
    {X : Set Real} (hX : X.Nonempty) : IsConnected X ↔ Set.OrdConnected X := by
  constructor
  · intro hconn
    exact (isPreconnected_iff_ordConnected (s := X)).1 hconn.2
  · intro hOrd
    constructor
    · exact hX
    · exact (isPreconnected_iff_ordConnected (s := X)).2 hOrd

/-  Helper for Theorem 2.8: the strict-interval property characterizes order-connectedness. -/

#print axioms recovered_7
alias «helperForTheorem_2_8_isConnected_iff_ordConnected_of_nonempty» := recovered_7

lemma recovered_8 (X : Set Real) :
    ( (∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X) ↔
        Set.OrdConnected X ) := by
  first
  | exact _root_.Set.forall_Icc_subset_of_lt_iff_ordConnected
  | exact _root_.Set.forall_Icc_subset_of_lt_iff_ordConnected (X := X)
  | solve | apply _root_.Set.forall_Icc_subset_of_lt_iff_ordConnected <;> assumption
  | solve | symm; apply _root_.Set.forall_Icc_subset_of_lt_iff_ordConnected <;> assumption

#print axioms recovered_8
alias «helperForTheorem_2_8_intervalProperty_lt_iff_ordConnected» := recovered_8

theorem recovered_9 (X : Set Real) (hX : X.Nonempty) :
    List.TFAE
      [TaoIsConnectedSubset Real X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X] := by
  first
  | exact _root_.connected_subset_real_tfae
  | exact _root_.connected_subset_real_tfae (X := X) (hX := hX)
  | solve | apply _root_.connected_subset_real_tfae <;> assumption
  | solve | symm; apply _root_.connected_subset_real_tfae <;> assumption

#print axioms recovered_9
alias «connected_subset_real_tfae» := recovered_9

def recovered_10 (X : Type*) [MetricSpace X] (E : Set X) : Prop :=
  IsPathConnected E

                                                                                     

example : @recovered_10 = (by first | exact @_root_.IsPathConnectedSubset | (apply _root_.IsPathConnectedSubset <;> assumption) | (intros; apply _root_.IsPathConnectedSubset <;> assumption)) := rfl
#print axioms recovered_10
abbrev IsPathConnectedSubset (X : Type*) [MetricSpace X] (E : Set X) : Prop :=
  IsPathConnected E

                                                                                     

lemma recovered_11 (X : Type*) [MetricSpace X]
    (E : Set X) : TaoIsConnectedSubset X E ↔ IsConnected E := by
  first
  | exact _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected
  | exact _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected (X := X) (E := E)
  | solve | apply _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected <;> assumption
  | solve | symm; apply _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected <;> assumption

#print axioms recovered_11
alias «helperForTheorem_2_9_isConnectedSubset_iff_isConnected» := recovered_11

lemma recovered_12 {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f) {E : Set X} (hE : IsConnected E) :
    IsConnected (f '' E) := by
  exact hE.image f hf.continuousOn

/-  Theorem 2.9: [Continuity preserves connectedness] Let `f : X → Y` be continuous between metric
spaces. If `E` is a connected subset of `X`, then `f(E)` is a connected subset of `Y`. -/

#print axioms recovered_12
alias «helperForTheorem_2_9_isConnected_image_of_continuous» := recovered_12

theorem recovered_13 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) :
    TaoIsConnectedSubset Y (f '' E) := by
  first
  | exact _root_.continuous_image_connected_subset
  | exact _root_.continuous_image_connected_subset (X := X) (Y := Y) (f := f) (hf := hf) (E := E) (hE := hE)
  | solve | apply _root_.continuous_image_connected_subset <;> assumption
  | solve | symm; apply _root_.continuous_image_connected_subset <;> assumption

#print axioms recovered_13
alias «continuous_image_connected_subset» := recovered_13

theorem recovered_14 {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) {y : ℝ} (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) :
    ∃ c ∈ E, f c = y := by
  exact _root_.intermediate_value_connected_subset (f := f) (a := a) (b := b) (y := y) hf hE ha hb hy

#print axioms recovered_14
alias «intermediate_value_connected_subset» := recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    {x y : Subtype E} (hxy : dist x y < (1 / 2 : ℝ)) : x = y := by
  have hle : dist x y ≤ (1 / 2 : ℝ) := by
    exact le_of_lt hxy
  have hle' : dist (x : X) (y : X) ≤ (1 / 2 : ℝ) := by
    simpa [Subtype.dist_eq] using hle
  have hle'' : discreteMetric (X := X) (x : X) (y : X) ≤ (1 / 2 : ℝ) := by
    simpa [hdisc (x : X) (y : X)] using hle'
  have hEq : (x : X) = (y : X) :=
    (discreteMetric_le_one_half_iff_eq (a := (x : X)) (b := (y : X))).1 hle''
  apply Subtype.ext
  exact hEq
#print axioms recovered_15
alias «helperForTheorem_2_11_subtype_eq_of_dist_lt_one_half» := recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (x : Subtype E) : IsOpen ({x} : Set (Subtype E)) := by
  classical
  refine (Metric.isOpen_iff).2 ?_
  intro y hy
  have hyEq : y = x := by
    simpa using hy
  refine ⟨(1 / 2 : ℝ), ?_, ?_⟩
  · nlinarith
  · intro z hz
    have hz' : dist x z < (1 / 2 : ℝ) := by
      have hz1 : dist z y < (1 / 2 : ℝ) := (Metric.mem_ball).1 hz
      have hz2 : dist z x < (1 / 2 : ℝ) := by
        simpa [hyEq] using hz1
      have hz3 : dist x z < (1 / 2 : ℝ) := by
        simpa [dist_comm] using hz2
      exact hz3
    have hzx : z = x := by
      have hzx' : x = z :=
        helperForTheorem_2_11_subtype_eq_of_dist_lt_one_half (hdisc := hdisc)
          (x := x) (y := z) hz'
      exact hzx'.symm
    simpa [hzx]

/-  Theorem 2.11: in the discrete metric, any subset with at least two distinct points is
disconnected (for the subspace topology). -/

#print axioms recovered_16
alias «helperForTheorem_2_11_isOpen_singleton_subtype» := recovered_16

theorem recovered_17 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (hE : ∃ x ∈ E, ∃ y ∈ E, x ≠ y) :
    IsDisconnectedSubset X E := by
  first
  | exact _root_.discreteMetric_disconnectedSubset_of_two_points
  | exact _root_.discreteMetric_disconnectedSubset_of_two_points (X := X) (hdisc := hdisc) (E := E) (hE := hE)
  | solve | apply _root_.discreteMetric_disconnectedSubset_of_two_points <;> assumption
  | solve | symm; apply _root_.discreteMetric_disconnectedSubset_of_two_points <;> assumption

#print axioms recovered_17
alias «discreteMetric_disconnectedSubset_of_two_points» := recovered_17

theorem recovered_18 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : TaoIsConnectedMetricSpace X)
    (hdisc : ∀ y1 y2 : Y, dist y1 y2 = discreteMetric (X := Y) y1 y2) (f : X → Y) :
    Continuous f ↔ ∀ x1 x2 : X, f x1 = f x2 := by
  first
  | exact _root_.continuous_iff_constant_of_connected_discrete
  | exact _root_.continuous_iff_constant_of_connected_discrete (X := X) (Y := Y) (hX := hX) (hdisc := hdisc) (f := f)
  | solve | apply _root_.continuous_iff_constant_of_connected_discrete <;> assumption
  | solve | symm; apply _root_.continuous_iff_constant_of_connected_discrete <;> assumption

#print axioms recovered_18
alias «continuous_iff_constant_of_connected_discrete» := recovered_18

theorem recovered_19 {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X E := by
  first
  | exact _root_.connected_subset_of_nonempty_path_connected
  | exact _root_.connected_subset_of_nonempty_path_connected (X := X) (E := E) (hE_nonempty := hE_nonempty) (hE_path := hE_path)
  | solve | apply _root_.connected_subset_of_nonempty_path_connected <;> assumption
  | solve | symm; apply _root_.connected_subset_of_nonempty_path_connected <;> assumption

#print axioms recovered_19
alias «connected_subset_of_nonempty_path_connected» := recovered_19

theorem recovered_20 {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X (closure E) := by
  first
  | exact _root_.connected_closure_of_path_connected_subset
  | exact _root_.connected_closure_of_path_connected_subset (X := X) (E := E) (hE_nonempty := hE_nonempty) (hE_path := hE_path)
  | solve | apply _root_.connected_closure_of_path_connected_subset <;> assumption
  | solve | symm; apply _root_.connected_closure_of_path_connected_subset <;> assumption

#print axioms recovered_20
alias «connected_closure_of_path_connected_subset» := recovered_20

theorem recovered_21 {X : Type*} [MetricSpace X] {E : Set X}
    (hE : TaoIsConnectedSubset X E) : TaoIsConnectedSubset X (closure E) := by
  first
  | exact _root_.connected_closure_of_connected_subset
  | exact _root_.connected_closure_of_connected_subset (X := X) (E := E) (hE := hE)
  | solve | apply _root_.connected_closure_of_connected_subset <;> assumption
  | solve | symm; apply _root_.connected_closure_of_connected_subset <;> assumption

#print axioms recovered_21
alias «connected_closure_of_connected_subset» := recovered_21

def recovered_22 (X : Type*) [MetricSpace X] (x y : X) : Prop :=
  ∃ C : Set X, TaoIsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C

                                                                  

example : @recovered_22 = (by first | exact @_root_.ConnectedInSubset | (apply _root_.ConnectedInSubset <;> assumption) | (intros; apply _root_.ConnectedInSubset <;> assumption)) := rfl
#print axioms recovered_22
abbrev ConnectedInSubset (X : Type*) [MetricSpace X] (x y : X) : Prop :=
  ∃ C : Set X, TaoIsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C

                                                                  

def recovered_23 (X : Type*) [MetricSpace X] (x : X) : Set X :=
  {y : X | ConnectedInSubset X x y}

                                                                                                      

example : @recovered_23 = (by first | exact @_root_.ConnectedInSubsetClass | (apply _root_.ConnectedInSubsetClass <;> assumption) | (intros; apply _root_.ConnectedInSubsetClass <;> assumption)) := rfl
#print axioms recovered_23
abbrev ConnectedInSubsetClass (X : Type*) [MetricSpace X] (x : X) : Set X :=
  {y : X | ConnectedInSubset X x y}

                                                                                                      

lemma recovered_24
    {X : Type*} [MetricSpace X] {x y : X} :
    ConnectedInSubset X x y ↔ y ∈ connectedComponent x := by
  first
  | exact _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent
  | exact _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent (X := X) (x := x) (y := y)
  | solve | apply _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent <;> assumption
  | solve | symm; apply _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent <;> assumption

#print axioms recovered_24
alias «helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent» := recovered_24

lemma recovered_25
    {X : Type*} [MetricSpace X] (x : X) :
    ConnectedInSubsetClass X x = connectedComponent x := by
  first
  | exact _root_.helperForProposition_2_22_class_eq_connectedComponent
  | exact _root_.helperForProposition_2_22_class_eq_connectedComponent (X := X) (x := x)
  | solve | apply _root_.helperForProposition_2_22_class_eq_connectedComponent <;> assumption
  | solve | symm; apply _root_.helperForProposition_2_22_class_eq_connectedComponent <;> assumption

#print axioms recovered_25
alias «helperForProposition_2_22_class_eq_connectedComponent» := recovered_25

lemma recovered_26
    {X : Type*} [MetricSpace X] :
    Equivalence (ConnectedInSubset X) := by
  first
  | exact _root_.helperForProposition_2_22_equivalence_connectedInSubset
  | exact _root_.helperForProposition_2_22_equivalence_connectedInSubset (X := X)
  | solve | apply _root_.helperForProposition_2_22_equivalence_connectedInSubset <;> assumption
  | solve | symm; apply _root_.helperForProposition_2_22_equivalence_connectedInSubset <;> assumption

#print axioms recovered_26
alias «helperForProposition_2_22_equivalence_connectedInSubset» := recovered_26

theorem recovered_27 (X : Type*) [MetricSpace X] :
    Equivalence (ConnectedInSubset X) ∧
      ∀ x : X, TaoIsConnectedSubset X (ConnectedInSubsetClass X x) ∧
        IsClosed (ConnectedInSubsetClass X x) := by
  first
  | exact _root_.connectedInSubset_equivalence_and_class_connected_closed
  | exact _root_.connectedInSubset_equivalence_and_class_connected_closed (X := X)
  | solve | apply _root_.connectedInSubset_equivalence_and_class_connected_closed <;> assumption
  | solve | symm; apply _root_.connectedInSubset_equivalence_and_class_connected_closed <;> assumption

#print axioms recovered_27
alias «connectedInSubset_equivalence_and_class_connected_closed» := recovered_27
end Section04
end Chap02



end Recovery_F_f5359ce2ba94c5319050e077
