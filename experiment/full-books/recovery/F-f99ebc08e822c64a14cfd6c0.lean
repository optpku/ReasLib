import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section02
import ReasLib.Analysis.MetricSpace.Boundary
import ReasLib.Topology.Order.Interval
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f99ebc08e822c64a14cfd6c0

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap01
section Section02

                                                                                          
                                                                  
                                             

abbrev recovered_0 (X : Type*) [MetricSpace X] (x0 : X) (r : Real) : Set X :=
  Metric.ball x0 r

                                                                                                   
                                                                                   
                                                                                    
                                                                                   
                         

example : @recovered_0 = (by first | exact @_root_.Metric.ball | (apply _root_.Metric.ball <;> assumption) | (intros; apply _root_.Metric.ball <;> assumption)) := rfl
#print axioms recovered_0
abbrev taoOpenBall (X : Type*) [MetricSpace X] (x0 : X) (r : Real) : Set X :=
  Metric.ball x0 r

                                                                                                   
                                                                                   
                                                                                    
                                                                                   
                         

def recovered_1 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E

                                                                                                

example : @recovered_1 = (by first | exact @_root_.IsInteriorPoint | (apply _root_.IsInteriorPoint <;> assumption) | (intros; apply _root_.IsInteriorPoint <;> assumption)) := rfl
#print axioms recovered_1
abbrev IsInteriorPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E

                                                                                                

def recovered_2 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Eᶜ

                                                                                         

example : @recovered_2 = (by first | exact @_root_.IsExteriorPoint | (apply _root_.IsExteriorPoint <;> assumption) | (intros; apply _root_.IsExteriorPoint <;> assumption)) := rfl
#print axioms recovered_2
abbrev IsExteriorPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Eᶜ

                                                                                         

def recovered_3 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r →
    ((Metric.ball x r) ∩ E).Nonempty ∧ ((Metric.ball x r) ∩ Eᶜ).Nonempty

                                                                                

example : @recovered_3 = (by first | exact @_root_.IsBoundaryPoint | (apply _root_.IsBoundaryPoint <;> assumption) | (intros; apply _root_.IsBoundaryPoint <;> assumption)) := rfl
#print axioms recovered_3
abbrev IsBoundaryPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r →
    ((Metric.ball x r) ∩ E).Nonempty ∧ ((Metric.ball x r) ∩ Eᶜ).Nonempty

                                                                                

lemma recovered_4 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsInteriorPoint E x ↔ x ∈ interior E := by
  first
  | exact _root_.isInteriorPoint_iff_mem_interior
  | exact _root_.isInteriorPoint_iff_mem_interior (X := X) (E := E) (x := x)
  | solve | apply _root_.isInteriorPoint_iff_mem_interior <;> assumption
  | solve | symm; apply _root_.isInteriorPoint_iff_mem_interior <;> assumption

#print axioms recovered_4
alias «isInteriorPoint_iff_mem_interior» := recovered_4

lemma recovered_5 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsExteriorPoint E x ↔ x ∈ interior (Eᶜ) := by
  first
  | exact _root_.isExteriorPoint_iff_mem_interior_compl
  | exact _root_.isExteriorPoint_iff_mem_interior_compl (X := X) (E := E) (x := x)
  | solve | apply _root_.isExteriorPoint_iff_mem_interior_compl <;> assumption
  | solve | symm; apply _root_.isExteriorPoint_iff_mem_interior_compl <;> assumption

#print axioms recovered_5
alias «isExteriorPoint_iff_mem_interior_compl» := recovered_5

lemma recovered_6 {X : Type*} [MetricSpace X] (s : Set X) (x : X) :
    x ∈ closure s ↔ ∀ r : ℝ, 0 < r → ((Metric.ball x r) ∩ s).Nonempty := by
  constructor
  · intro hx r hr
    rcases (Metric.mem_closure_iff.mp hx) r hr with ⟨y, hy_s, hy_dist⟩
    have hy_ball : y ∈ Metric.ball x r := Metric.mem_ball'.2 hy_dist
    refine ⟨y, ?_⟩
    exact ⟨hy_ball, hy_s⟩
  · intro hx
    apply Metric.mem_closure_iff.mpr
    intro r hr
    rcases hx r hr with ⟨y, hy⟩
    rcases hy with ⟨hy_ball, hy_s⟩
    have hy_dist : dist x y < r := Metric.mem_ball'.1 hy_ball
    exact ⟨y, hy_s, hy_dist⟩
#print axioms recovered_6
alias «mem_closure_iff_forall_ball_inter_nonempty» := recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X]
    (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ closure E ∩ closure (Eᶜ) := by
  first
  | exact _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl
  | exact _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl (X := X) (E := E) (x := x)
  | solve | apply _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl <;> assumption
  | solve | symm; apply _root_.isBoundaryPoint_iff_mem_closure_inter_closure_compl <;> assumption

#print axioms recovered_7
alias «isBoundaryPoint_iff_mem_closure_inter_closure_compl» := recovered_7

lemma recovered_8 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsBoundaryPoint E x ↔ x ∈ frontier E := by
  first
  | exact _root_.Metric.mem_frontier_iff_ball_intersects
  | exact _root_.Metric.mem_frontier_iff_ball_intersects (X := X) (E := E) (x := x)
  | solve | apply _root_.Metric.mem_frontier_iff_ball_intersects <;> assumption
  | solve | symm; apply _root_.Metric.mem_frontier_iff_ball_intersects <;> assumption

#print axioms recovered_8
alias «isBoundaryPoint_iff_mem_frontier» := recovered_8

def recovered_9 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsInteriorPoint E x}

                                                             

example : @recovered_9 = (by first | exact @_root_.interiorSet | (apply _root_.interiorSet <;> assumption) | (intros; apply _root_.interiorSet <;> assumption)) := rfl
#print axioms recovered_9
abbrev interiorSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsInteriorPoint E x}

                                                             

def recovered_10 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsExteriorPoint E x}

                                                                                           

example : @recovered_10 = (by first | exact @_root_.exteriorSet | (apply _root_.exteriorSet <;> assumption) | (intros; apply _root_.exteriorSet <;> assumption)) := rfl
#print axioms recovered_10
abbrev exteriorSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | IsExteriorPoint E x}

                                                                                           

def recovered_11 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ¬ IsInteriorPoint E x ∧ ¬ IsExteriorPoint E x}

                                                      

example : @recovered_11 = (by first | exact @_root_.boundarySet | (apply _root_.boundarySet <;> assumption) | (intros; apply _root_.boundarySet <;> assumption)) := rfl
#print axioms recovered_11
abbrev boundarySet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ¬ IsInteriorPoint E x ∧ ¬ IsExteriorPoint E x}

                                                      

lemma recovered_12 {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E = interior E := by
  first
  | exact _root_.interiorSet_eq_interior
  | exact _root_.interiorSet_eq_interior (X := X) (E := E)
  | solve | apply _root_.interiorSet_eq_interior <;> assumption
  | solve | symm; apply _root_.interiorSet_eq_interior <;> assumption

#print axioms recovered_12
alias «interiorSet_eq_interior» := recovered_12

lemma recovered_13 {X : Type*} [MetricSpace X] (E : Set X) :
    exteriorSet E = interior (Eᶜ) := by
  first
  | exact _root_.exteriorSet_eq_interior_compl
  | exact _root_.exteriorSet_eq_interior_compl (X := X) (E := E)
  | solve | apply _root_.exteriorSet_eq_interior_compl <;> assumption
  | solve | symm; apply _root_.exteriorSet_eq_interior_compl <;> assumption

#print axioms recovered_13
alias «exteriorSet_eq_interior_compl» := recovered_13

lemma recovered_14 {X : Type*} [MetricSpace X] (E : Set X) :
    boundarySet E = frontier E := by
  first
  | exact _root_.boundarySet_eq_frontier
  | exact _root_.boundarySet_eq_frontier (X := X) (E := E)
  | solve | apply _root_.boundarySet_eq_frontier <;> assumption
  | solve | symm; apply _root_.boundarySet_eq_frontier <;> assumption

#print axioms recovered_14
alias «boundarySet_eq_frontier» := recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X] (E : Set X) :
    (∀ x0, x0 ∈ interiorSet E → x0 ∈ E) ∧
    (∀ x0, x0 ∈ exteriorSet E → x0 ∉ E) ∧
    (interiorSet E ∩ exteriorSet E = (∅ : Set X)) ∧
    (∀ x0, x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E)) := by
  first
  | exact _root_.proposition_1_11
  | exact _root_.proposition_1_11 (X := X) (E := E)
  | solve | apply _root_.proposition_1_11 <;> assumption
  | solve | symm; apply _root_.proposition_1_11 <;> assumption

#print axioms recovered_15
alias «proposition_1_11» := recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ interiorSet E → x0 ∈ E := by
  intro hx0
  rcases hx0 with ⟨r, hrpos, hsubset⟩
  have hxball : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hrpos
  exact hsubset hxball
#print axioms recovered_16
alias «mem_of_mem_interiorSet» := recovered_16

lemma recovered_17 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ exteriorSet E → x0 ∉ E := by
  intro hx0
  rcases hx0 with ⟨r, hrpos, hsubset⟩
  have hxball : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hrpos
  have hxcompl : x0 ∈ Eᶜ := hsubset hxball
  simpa using hxcompl
#print axioms recovered_17
alias «mem_compl_of_mem_exteriorSet» := recovered_17

lemma recovered_18 {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∩ exteriorSet E = (∅ : Set X) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxI, hxE⟩
    have hxmem : x ∈ E := mem_of_mem_interiorSet (x0 := x) hxI
    have hxnot : x ∉ E := mem_compl_of_mem_exteriorSet (x0 := x) hxE
    exact (hxnot hxmem).elim
  · intro hx
    cases hx
#print axioms recovered_18
alias «interiorSet_inter_exteriorSet_eq_empty» := recovered_18

lemma recovered_19 {X : Type*} [MetricSpace X] {E : Set X} {x0 : X} :
    x0 ∈ boundarySet E → (x0 ∈ E ∨ x0 ∉ E) := by
  intro _
  classical
  exact Classical.em (x0 ∈ E)
#print axioms recovered_19
alias «mem_or_not_mem_of_mem_boundarySet» := recovered_19

lemma recovered_20 : (1 : ℝ) < 2 := by
  norm_num
#print axioms recovered_20
alias «helperForProposition_1_12_one_lt_two» := recovered_20

lemma recovered_21 :
    interior (Set.Ico (1 : ℝ) 2) = Set.Ioo (1 : ℝ) 2 := by
  first
  | exact _root_.interior_Ico
  | solve | apply _root_.interior_Ico <;> assumption
  | solve | symm; apply _root_.interior_Ico <;> assumption

#print axioms recovered_21
alias «helperForProposition_1_12_interior_Ico» := recovered_21

lemma recovered_22 :
    interior ((Set.Ico (1 : ℝ) 2)ᶜ) = Set.Iio (1 : ℝ) ∪ Set.Ioi (2 : ℝ) := by
  have hne : (1 : ℝ) ≠ 2 := ne_of_lt helperForProposition_1_12_one_lt_two
  ext x
  simp [interior_compl, closure_Ico hne, Set.mem_Icc]
  by_cases h1 : x < (1 : ℝ)
  · have h1' : ¬ (1 : ℝ) ≤ x := not_le_of_gt h1
    constructor
    · intro _
      exact Or.inl h1
    · intro _ hle
      exact (h1' hle).elim
  · have h1' : (1 : ℝ) ≤ x := le_of_not_gt h1
    constructor
    · intro hx
      exact Or.inr (hx h1')
    · intro hx _
      cases hx with
      | inl hlt => exact (h1 hlt).elim
      | inr hgt => exact hgt
#print axioms recovered_22
alias «helperForProposition_1_12_interior_compl_Ico» := recovered_22

lemma recovered_23 :
    frontier (Set.Ico (1 : ℝ) 2) = ({1, 2} : Set ℝ) := by
  exact frontier_Ico (a := (1 : ℝ)) (b := 2) helperForProposition_1_12_one_lt_two
#print axioms recovered_23
alias «helperForProposition_1_12_frontier_Ico» := recovered_23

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
  | solve | symm; apply _root_.real_Ico_interior_exterior_boundary <;> assumption

#print axioms recovered_24
alias «real_Ico_interior_exterior_boundary» := recovered_24

lemma recovered_25
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ ({x} : Set X) := by
  have hopen : IsOpen ({x} : Set X) := isOpen_discrete _
  have hopen' :
      ∀ y ∈ ({x} : Set X), ∃ r > 0, Metric.ball y r ⊆ ({x} : Set X) :=
    (Metric.isOpen_iff).1 hopen
  have hxmem : x ∈ ({x} : Set X) := by
    simp
  exact hopen' x hxmem
#print axioms recovered_25
alias «helperForProposition_1_13_exists_ball_subset_singleton» := recovered_25

lemma recovered_26
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ E → x ∈ interiorSet E := by
  intro hxE
  rcases helperForProposition_1_13_exists_ball_subset_singleton (X := X) x with
    ⟨r, hrpos, hball⟩
  refine ⟨r, hrpos, ?_⟩
  have hsubset : ({x} : Set X) ⊆ E := (Set.singleton_subset_iff).2 hxE
  intro y hy
  exact hsubset (hball hy)
#print axioms recovered_26
alias «helperForProposition_1_13_mem_interiorSet_of_mem» := recovered_26

lemma recovered_27
    {X : Type*} [MetricSpace X] [DiscreteTopology X] {E : Set X} {x : X} :
    x ∈ Eᶜ → x ∈ exteriorSet E := by
  intro hxE
  rcases helperForProposition_1_13_exists_ball_subset_singleton (X := X) x with
    ⟨r, hrpos, hball⟩
  refine ⟨r, hrpos, ?_⟩
  have hsubset : ({x} : Set X) ⊆ Eᶜ := (Set.singleton_subset_iff).2 hxE
  intro y hy
  exact hsubset (hball hy)
#print axioms recovered_27
alias «helperForProposition_1_13_mem_exteriorSet_of_mem_compl» := recovered_27

lemma recovered_28
    {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    boundarySet E = (∅ : Set X) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxI, hxE⟩
    classical
    by_cases hxmem : x ∈ E
    · have hxI' : IsInteriorPoint E x := by
        have hxint : x ∈ interiorSet E :=
          helperForProposition_1_13_mem_interiorSet_of_mem (E := E) (x := x) hxmem
        simpa [interiorSet] using hxint
      exact (hxI hxI').elim
    · have hxmem' : x ∈ Eᶜ := by
        simpa using hxmem
      have hxE' : IsExteriorPoint E x := by
        have hxext : x ∈ exteriorSet E :=
          helperForProposition_1_13_mem_exteriorSet_of_mem_compl (E := E) (x := x) hxmem'
        simpa [exteriorSet] using hxext
      exact (hxE hxE').elim
  · intro hx
    cases hx
#print axioms recovered_28
alias «helperForProposition_1_13_boundarySet_eq_empty» := recovered_28

lemma recovered_29 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    interiorSet E = E ∧ exteriorSet E = Eᶜ ∧ boundarySet E = (∅ : Set X) := by
  first
  | exact _root_.proposition_1_13
  | exact _root_.proposition_1_13 (X := X) (E := E)
  | solve | apply _root_.proposition_1_13 <;> assumption
  | solve | symm; apply _root_.proposition_1_13 <;> assumption

#print axioms recovered_29
alias «proposition_1_13» := recovered_29

def recovered_30 {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty}

                                                                             

example : @recovered_30 = (by first | exact @_root_.closureSet | (apply _root_.closureSet <;> assumption) | (intros; apply _root_.closureSet <;> assumption)) := rfl
#print axioms recovered_30
abbrev closureSet {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {x | ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty}

                                                                             

def recovered_31 {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty

                                                             

example : @recovered_31 = (by first | exact @_root_.IsAdherentPoint | (apply _root_.IsAdherentPoint <;> assumption) | (intros; apply _root_.IsAdherentPoint <;> assumption)) := rfl
#print axioms recovered_31
abbrev IsAdherentPoint {X : Type*} [MetricSpace X] (E : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → (Metric.ball x r ∩ E).Nonempty

                                                             

lemma recovered_32 {X : Type*} [MetricSpace X] (E : Set X) (x : X) :
    IsAdherentPoint E x ↔ x ∈ closure E := by
  first
  | exact _root_.isAdherentPoint_iff_mem_closure
  | exact _root_.isAdherentPoint_iff_mem_closure (X := X) (E := E) (x := x)
  | solve | apply _root_.isAdherentPoint_iff_mem_closure <;> assumption
  | solve | symm; apply _root_.isAdherentPoint_iff_mem_closure <;> assumption

#print axioms recovered_32
alias «isAdherentPoint_iff_mem_closure» := recovered_32

lemma recovered_33 {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = {x | IsAdherentPoint E x} := by
  first
  | exact _root_.closureSet_eq_setOf_isAdherentPoint
  | exact _root_.closureSet_eq_setOf_isAdherentPoint (X := X) (E := E)
  | solve | apply _root_.closureSet_eq_setOf_isAdherentPoint <;> assumption
  | solve | symm; apply _root_.closureSet_eq_setOf_isAdherentPoint <;> assumption

#print axioms recovered_33
alias «closureSet_eq_setOf_isAdherentPoint» := recovered_33

lemma recovered_34 {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = closure E := by
  first
  | exact _root_.closureSet_eq_closure
  | exact _root_.closureSet_eq_closure (X := X) (E := E)
  | solve | apply _root_.closureSet_eq_closure <;> assumption
  | solve | symm; apply _root_.closureSet_eq_closure <;> assumption

#print axioms recovered_34
alias «closureSet_eq_closure» := recovered_34

lemma recovered_35
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ x0 ∈ closure E := by
  constructor
  · intro hAd
    refine (Metric.mem_closure_iff).2 ?_
    intro ε hε
    have hnon : (Metric.ball x0 ε ∩ E).Nonempty := hAd ε hε
    rcases hnon with ⟨y, hy⟩
    have hyball : y ∈ Metric.ball x0 ε := hy.1
    have hyE : y ∈ E := hy.2
    have hdist : dist x0 y < ε := by
      have hdist' : dist y x0 < ε := (Metric.mem_ball).1 hyball
      simpa [dist_comm] using hdist'
    exact ⟨y, hyE, hdist⟩
  · intro hxcl
    intro ε hε
    have h := (Metric.mem_closure_iff).1 hxcl ε hε
    rcases h with ⟨y, hyE, hdist⟩
    have hyball : y ∈ Metric.ball x0 ε := by
      have hdist' : dist y x0 < ε := by
        simpa [dist_comm] using hdist
      exact (Metric.mem_ball).2 hdist'
    refine ⟨y, ?_⟩
    exact ⟨hyball, hyE⟩
#print axioms recovered_35
alias «helperForProposition_1_14_isAdherentPoint_iff_mem_closure» := recovered_35

lemma recovered_36
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0 := by
  constructor
  · intro hAd
    classical
    by_cases hI : IsInteriorPoint E x0
    · exact Or.inl hI
    · right
      intro r hrpos
      have hE : (Metric.ball x0 r ∩ E).Nonempty := hAd r hrpos
      have hnot : ¬ Metric.ball x0 r ⊆ E := by
        intro hsubset
        apply hI
        exact ⟨r, hrpos, hsubset⟩
      rcases Set.not_subset.mp hnot with ⟨y, hyball, hyE⟩
      have hyc : y ∈ Eᶜ := by
        simpa using hyE
      have hEc : (Metric.ball x0 r ∩ Eᶜ).Nonempty := by
        refine ⟨y, ?_⟩
        exact ⟨hyball, hyc⟩
      exact ⟨hE, hEc⟩
  · intro h
    intro r hrpos
    cases h with
    | inl hI =>
        rcases hI with ⟨r0, hr0pos, hsubset⟩
        have hxE : x0 ∈ E := hsubset (Metric.mem_ball_self hr0pos)
        have hxball : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hrpos
        refine ⟨x0, ?_⟩
        exact ⟨hxball, hxE⟩
    | inr hB =>
        exact (hB r hrpos).1
#print axioms recovered_36
alias «helperForProposition_1_14_adherent_iff_interior_or_boundary» := recovered_36

lemma recovered_37
    {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0) := by
  constructor
  · intro hAd
    have hxcl : x0 ∈ closure E :=
      (helperForProposition_1_14_isAdherentPoint_iff_mem_closure (E := E) (x0 := x0)).1 hAd
    rcases (mem_closure_iff_seq_limit).1 hxcl with ⟨u, huE, huT⟩
    exact ⟨u, huE, huT⟩
  · intro hseq
    rcases hseq with ⟨u, huE, huT⟩
    have hxcl : x0 ∈ closure E :=
      (mem_closure_iff_seq_limit).2 ⟨u, huE, huT⟩
    exact
      (helperForProposition_1_14_isAdherentPoint_iff_mem_closure (E := E) (x0 := x0)).2 hxcl
#print axioms recovered_37
alias «helperForProposition_1_14_adherent_iff_exists_seq_tendsto» := recovered_37

lemma recovered_38 {X : Type*} [MetricSpace X] (E : Set X) (x0 : X) :
    (IsAdherentPoint E x0 ↔ IsInteriorPoint E x0 ∨ IsBoundaryPoint E x0) ∧
    (IsAdherentPoint E x0 ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ E) ∧
        Filter.Tendsto u Filter.atTop (nhds x0)) := by
  first
  | exact _root_.proposition_1_14
  | exact _root_.proposition_1_14 (X := X) (E := E) (x0 := x0)
  | solve | apply _root_.proposition_1_14 <;> assumption
  | solve | symm; apply _root_.proposition_1_14 <;> assumption

#print axioms recovered_38
alias «proposition_1_14» := recovered_38

lemma recovered_39
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = (exteriorSet E)ᶜ := by
  ext x
  constructor
  · intro hx
    change x ∉ exteriorSet E
    intro hxext
    rcases hxext with ⟨r, hrpos, hsubset⟩
    have hnon : (Metric.ball x r ∩ E).Nonempty := hx r hrpos
    rcases hnon with ⟨y, hy⟩
    have hyE : y ∈ E := hy.2
    have hycompl : y ∈ Eᶜ := hsubset hy.1
    have hycontra : y ∉ E := by
      simpa using hycompl
    exact (hycontra hyE).elim
  · intro hx
    change x ∉ exteriorSet E at hx
    intro r hrpos
    classical
    by_contra hnon
    have hsubset : Metric.ball x r ⊆ Eᶜ := by
      intro y hyBall
      change y ∉ E
      intro hyE
      apply hnon
      exact ⟨y, ⟨hyBall, hyE⟩⟩
    have hxext : x ∈ exteriorSet E := by
      exact ⟨r, hrpos, hsubset⟩
    exact (hx hxext).elim
#print axioms recovered_39
alias «helperForTheorem_1_3_closureSet_eq_compl_exteriorSet» := recovered_39

lemma recovered_40
    {X : Type*} [MetricSpace X] (E : Set X) :
    interiorSet E ∪ boundarySet E = (exteriorSet E)ᶜ := by
  ext x
  constructor
  · intro hx
    rcases hx with hxI | hxB
    · change x ∉ exteriorSet E
      intro hxE
      have hxIntExt : x ∈ interiorSet E ∩ exteriorSet E := ⟨hxI, hxE⟩
      have hxEmpty : x ∈ (∅ : Set X) := by
        simpa [interiorSet_inter_exteriorSet_eq_empty (E := E)] using hxIntExt
      exact hxEmpty.elim
    · change x ∉ exteriorSet E
      have hxB' : ¬ IsInteriorPoint E x ∧ ¬ IsExteriorPoint E x := by
        simpa [boundarySet] using hxB
      intro hxE
      have hxE' : IsExteriorPoint E x := by
        simpa [exteriorSet] using hxE
      exact hxB'.2 hxE'
  · intro hx
    change x ∉ exteriorSet E at hx
    classical
    by_cases hI : x ∈ interiorSet E
    · exact Or.inl hI
    · right
      have hxI' : ¬ IsInteriorPoint E x := by
        simpa [interiorSet] using hI
      have hxE' : ¬ IsExteriorPoint E x := by
        intro hxE
        apply hx
        simpa [exteriorSet] using hxE
      change x ∈ boundarySet E
      exact ⟨hxI', hxE'⟩
#print axioms recovered_40
alias «helperForTheorem_1_3_interiorSet_union_boundarySet_eq_compl_exteriorSet» := recovered_40

theorem recovered_41
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet (X := X) (E := E)
  | solve | apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet <;> assumption
  | solve | symm; apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet <;> assumption

#print axioms recovered_41
alias «closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet» := recovered_41

lemma recovered_42
    {X : Type*} [MetricSpace X] (E : Set X) :
    closureSet E = interiorSet E ∪ boundarySet E ∧
    closureSet E = (exteriorSet E)ᶜ := by
  first
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet
  | exact _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet (X := X) (E := E)
  | solve | apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet <;> assumption
  | solve | symm; apply _root_.closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet <;> assumption

#print axioms recovered_42
alias «closureSet_eq_interiorSet_union_boundarySet_and_compl_exteriorSet'» := recovered_42

def recovered_43 {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ⊆ E

                                                                             

example : @recovered_43 = (by first | exact @_root_.IsClosedSet | (apply _root_.IsClosedSet <;> assumption) | (intros; apply _root_.IsClosedSet <;> assumption)) := rfl
#print axioms recovered_43
abbrev IsClosedSet {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ⊆ E

                                                                             

def recovered_44 {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ∩ E = (∅ : Set X)

                                                                   

example : @recovered_44 = (by first | exact @_root_.IsOpenSet | (apply _root_.IsOpenSet <;> assumption) | (intros; apply _root_.IsOpenSet <;> assumption)) := rfl
#print axioms recovered_44
abbrev IsOpenSet {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  frontier E ∩ E = (∅ : Set X)

                                                                   

lemma recovered_45 {X : Type*} [MetricSpace X] (E : Set X) :
    IsClosedSet E ↔ IsClosed E := by
  first
  | exact _root_.isClosedSet_iff_isClosed
  | exact _root_.isClosedSet_iff_isClosed (X := X) (E := E)
  | solve | apply _root_.isClosedSet_iff_isClosed <;> assumption
  | solve | symm; apply _root_.isClosedSet_iff_isClosed <;> assumption

#print axioms recovered_45
alias «isClosedSet_iff_isClosed» := recovered_45

lemma recovered_46 {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpenSet E ↔ IsOpen E := by
  first
  | exact _root_.isOpenSet_iff_isOpen
  | exact _root_.isOpenSet_iff_isOpen (X := X) (E := E)
  | solve | apply _root_.isOpenSet_iff_isOpen <;> assumption
  | solve | symm; apply _root_.isOpenSet_iff_isOpen <;> assumption

#print axioms recovered_46
alias «isOpenSet_iff_isOpen» := recovered_46

lemma recovered_47 {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) := by
  first
  | exact _root_.proposition_1_15
  | exact _root_.proposition_1_15 (X := X)
  | solve | apply _root_.proposition_1_15 <;> assumption
  | solve | symm; apply _root_.proposition_1_15 <;> assumption

#print axioms recovered_47
alias «proposition_1_15» := recovered_47

lemma recovered_48 {X : Type*} [MetricSpace X] :
    IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
    IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X) := by
  first
  | exact _root_.proposition_1_15
  | exact _root_.proposition_1_15 (X := X)
  | solve | apply _root_.proposition_1_15 <;> assumption
  | solve | symm; apply _root_.proposition_1_15 <;> assumption

#print axioms recovered_48
alias «open_closed_univ_empty» := recovered_48

lemma recovered_49 {X : Type*} [MetricSpace X] [DiscreteTopology X] (E : Set X) :
    IsOpen E ∧ IsClosed E := by
  first
  | exact _root_.proposition_1_16
  | exact _root_.proposition_1_16 (X := X) (E := E)
  | solve | apply _root_.proposition_1_16 <;> assumption
  | solve | symm; apply _root_.proposition_1_16 <;> assumption

#print axioms recovered_49
alias «proposition_1_16» := recovered_49

lemma recovered_50 {X : Type*} [MetricSpace X] (E : Set X) :
    (IsOpen E ↔ E = interior E) ∧
    (IsOpen E ↔ ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ E) := by
  constructor
  · simpa [eq_comm] using (interior_eq_iff_isOpen (s := E)).symm
  · simpa using (Metric.isOpen_iff (s := E))
#print axioms recovered_50
alias «helperForProposition_1_17_part_a» := recovered_50

lemma recovered_51 {X : Type*} [MetricSpace X] (E : Set X) :
    (IsClosed E ↔ ∀ x, IsAdherentPoint E x → x ∈ E) ∧
    (IsClosed E ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ E) →
        ∀ x, Filter.Tendsto u Filter.atTop (nhds x) → x ∈ E) := by
  constructor
  · constructor
    · intro hClosed x hx
      have hxcl :
          x ∈ closure E :=
        (helperForProposition_1_14_isAdherentPoint_iff_mem_closure
          (E := E) (x0 := x)).1 hx
      have hsubset : closure E ⊆ E :=
        (closure_subset_iff_isClosed (s := E)).2 hClosed
      exact hsubset hxcl
    · intro h
      have hsubset : closure E ⊆ E := by
        intro x hxcl
        have hxad :
            IsAdherentPoint E x :=
          (helperForProposition_1_14_isAdherentPoint_iff_mem_closure
            (E := E) (x0 := x)).2 hxcl
        exact h x hxad
      exact (closure_subset_iff_isClosed (s := E)).1 hsubset
  · constructor
    · intro hClosed u hu x hx
      have hEvent : ∀ᶠ n in Filter.atTop, u n ∈ E :=
        Filter.Eventually.of_forall hu
      exact IsClosed.mem_of_tendsto hClosed hx hEvent
    · intro hseq
      have hsubset : closure E ⊆ E := by
        intro x hxcl
        rcases (mem_closure_iff_seq_limit).1 hxcl with ⟨u, hu, hx⟩
        exact hseq u hu x hx
      exact (closure_subset_iff_isClosed (s := E)).1 hsubset
#print axioms recovered_51
alias «helperForProposition_1_17_part_b» := recovered_51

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
  constructor
  · intro x0 r hr
    constructor
    · exact Metric.isOpen_ball
    · exact Metric.isClosed_closedBall
  · constructor
    · intro x0
      simpa using (isClosed_singleton : IsClosed ({x0} : Set X))
    · constructor
      · intro E
        simpa using (isOpen_compl_iff (s := Eᶜ))
      · constructor
        · intro n E hE
          exact isOpen_iInter_of_finite hE
        · constructor
          · intro n F hF
            exact isClosed_iUnion_of_finite hF
          · constructor
            · intro I E hE
              exact isOpen_iUnion hE
            · intro I F hF
              exact isClosed_iInter hF
#print axioms recovered_52
alias «helperForProposition_1_17_parts_c_to_g» := recovered_52

lemma recovered_53 {X : Type*} [MetricSpace X] (E : Set X) :
    IsOpen (interior E) ∧
    interior E ⊆ E ∧
    (∀ V, IsOpen V → V ⊆ E → V ⊆ interior E) ∧
    IsClosed (closure E) ∧
    E ⊆ closure E ∧
    (∀ K, IsClosed K → E ⊆ K → closure E ⊆ K) := by
  constructor
  · exact isOpen_interior
  · constructor
    · exact interior_subset
    · constructor
      · intro V hVopen hVsub
        exact interior_maximal hVsub hVopen
      · constructor
        · exact isClosed_closure
        · constructor
          · exact subset_closure
          · intro K hK hEsub
            exact closure_minimal hEsub hK
#print axioms recovered_53
alias «helperForProposition_1_17_part_h» := recovered_53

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
  | exact _root_.proposition_1_17 (X := X)
  | solve | apply _root_.proposition_1_17 <;> assumption
  | solve | symm; apply _root_.proposition_1_17 <;> assumption

#print axioms recovered_54
alias «proposition_1_17» := recovered_54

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
  | exact _root_.proposition_1_17
  | exact _root_.proposition_1_17 (X := X)
  | solve | apply _root_.proposition_1_17 <;> assumption
  | solve | symm; apply _root_.proposition_1_17 <;> assumption

#print axioms recovered_55
alias «proposition_1_17'» := recovered_55

lemma recovered_56 : ¬ IsOpen (Set.Ico (1 : ℝ) 2) := by
  intro hopen
  have hInterior : interior (Set.Ico (1 : ℝ) 2) = Set.Ico (1 : ℝ) 2 :=
    IsOpen.interior_eq hopen
  have hEq : Set.Ico (1 : ℝ) 2 = Set.Ioo (1 : ℝ) 2 := by
    calc
      Set.Ico (1 : ℝ) 2 = interior (Set.Ico (1 : ℝ) 2) := by
        symm
        exact hInterior
      _ = Set.Ioo (1 : ℝ) 2 := helperForProposition_1_12_interior_Ico
  have hmem : (1 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := by
    simp [Set.mem_Ico]
  have hmem' : (1 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := by
    simpa [hEq] using hmem
  have hnot : (1 : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by
    simp [Set.mem_Ioo]
  exact (hnot hmem').elim
#print axioms recovered_56
alias «real_Ico_one_two_not_isOpen» := recovered_56

lemma recovered_57 : ¬ IsClosed (Set.Ico (1 : ℝ) 2) := by
  intro hclosed
  have hclosure : closure (Set.Ico (1 : ℝ) 2) = Set.Ico (1 : ℝ) 2 :=
    IsClosed.closure_eq hclosed
  have hne : (1 : ℝ) ≠ 2 := ne_of_lt helperForProposition_1_12_one_lt_two
  have hclosureIcc : closure (Set.Ico (1 : ℝ) 2) = Set.Icc (1 : ℝ) 2 := by
    simpa using (closure_Ico (a := (1 : ℝ)) (b := 2) hne)
  have hmemIcc : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    exact ⟨le_of_lt helperForProposition_1_12_one_lt_two, le_rfl⟩
  have hmemClosure : (2 : ℝ) ∈ closure (Set.Ico (1 : ℝ) 2) := by
    rw [hclosureIcc]
    exact hmemIcc
  have hmemIco : (2 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := by
    rw [← hclosure]
    exact hmemClosure
  have hnot : (2 : ℝ) ∉ Set.Ico (1 : ℝ) 2 := by
    simp [Set.mem_Ico]
  exact (hnot hmemIco).elim
#print axioms recovered_57
alias «real_Ico_one_two_not_isClosed» := recovered_57

lemma recovered_58 :
    ¬ IsOpen ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isOpen")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isOpen") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isOpen") <;> assumption

#print axioms recovered_58
alias «ulift_Ico_one_two_not_isOpen» := recovered_58

lemma recovered_59 :
    ¬ IsClosed ((ULift.down : ULift ℝ → ℝ) ⁻¹' Set.Ico (1 : ℝ) 2) := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isClosed")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isClosed") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap01.section02.0.ulift_Ico_one_two_not_isClosed") <;> assumption

#print axioms recovered_59
alias «ulift_Ico_one_two_not_isClosed» := recovered_59

lemma recovered_60 :
    (∀ {X : Type*} [MetricSpace X], IsOpen (Set.univ : Set X) ∧ IsClosed (Set.univ : Set X) ∧
      IsOpen (∅ : Set X) ∧ IsClosed (∅ : Set X)) ∧
    (∃ (X : Type*), ∃ h : MetricSpace X, ∃ E : Set X, ¬ IsOpen E ∧ ¬ IsClosed E) ∧
    (∀ {X : Type*} [MetricSpace X], ∀ E : Set X, IsOpen E ↔ IsClosed (Eᶜ)) := by
  first
  | exact _root_.proposition_1_35
  | solve | apply _root_.proposition_1_35 <;> assumption
  | solve | symm; apply _root_.proposition_1_35 <;> assumption

#print axioms recovered_60
alias «proposition_1_35» := recovered_60
end Section02
end Chap01



end Recovery_F_f99ebc08e822c64a14cfd6c0
