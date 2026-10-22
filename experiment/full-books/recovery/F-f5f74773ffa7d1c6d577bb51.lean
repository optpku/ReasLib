import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section01
import ReasLib.Analysis.OneVariable.Darboux
import ReasLib.Analysis.SpecialFunctions.Dirichlet
import ReasLib.Analysis.SpecialFunctions.Inv
import ReasLib.Analysis.SpecialFunctions.Step
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5f74773ffa7d1c6d577bb51



section Chap05
section Section01

open scoped BigOperators

                                                                             
                                                                          
                                                                              
                                                                     
                                                                       

variable {a b : ℝ}

                                                                    

def IntervalPartition.recovered_1 (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.points i.succ - P.points (Fin.castSucc i)

                                                           

example : @IntervalPartition.recovered_1 = (by first | exact @_root_.IntervalPartition.delta | (apply _root_.IntervalPartition.delta <;> assumption) | (intros; apply _root_.IntervalPartition.delta <;> assumption)) := rfl
#print axioms IntervalPartition.recovered_1
abbrev IntervalPartition.delta (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.points i.succ - P.points (Fin.castSucc i)

                                                           

noncomputable def recovered_2 (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

                                                            

example : @recovered_2 = (by first | exact @_root_.lowerTag | (apply _root_.lowerTag <;> assumption) | (intros; apply _root_.lowerTag <;> assumption)) := rfl
#print axioms recovered_2
noncomputable abbrev lowerTag (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

                                                            

noncomputable def recovered_3 (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

                                              

example : @recovered_3 = (by first | exact @_root_.upperTag | (apply _root_.upperTag <;> assumption) | (intros; apply _root_.upperTag <;> assumption)) := rfl
#print axioms recovered_3
noncomputable abbrev upperTag (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

                                              

noncomputable def recovered_4 (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, lowerTag f P i * P.delta i

                                              

example : @recovered_4 = (by first | exact @_root_.lowerDarbouxSum | (apply _root_.lowerDarbouxSum <;> assumption) | (intros; apply _root_.lowerDarbouxSum <;> assumption)) := rfl
#print axioms recovered_4
noncomputable abbrev lowerDarbouxSum (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, lowerTag f P i * P.delta i

                                              

noncomputable def recovered_5 (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, upperTag f P i * P.delta i

                                                                           
                                                          
                                                   

example : @recovered_5 = (by first | exact @_root_.upperDarbouxSum | (apply _root_.upperDarbouxSum <;> assumption) | (intros; apply _root_.upperDarbouxSum <;> assumption)) := rfl
#print axioms recovered_5
noncomputable abbrev upperDarbouxSum (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, upperTag f P i * P.delta i

                                                                           
                                                          
                                                   

lemma recovered_6 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P : IntervalPartition a b) :
    m * (b - a) ≤ lowerDarbouxSum f P ∧
      lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧
      upperDarbouxSum f P ≤ M * (b - a) := by
  first
  | exact _root_.lower_upper_sum_bounds
  | exact _root_.lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) (hmin := hmin) (hmax := hmax) (P := P)
  | solve | apply _root_.lower_upper_sum_bounds <;> assumption
  | solve | symm; apply _root_.lower_upper_sum_bounds <;> assumption

#print axioms recovered_6
alias «lower_upper_sum_bounds» := recovered_6

noncomputable def recovered_7 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))

                                                                         
                     

example : @recovered_7 = (by first | exact @_root_.lowerDarbouxIntegral | (apply _root_.lowerDarbouxIntegral <;> assumption) | (intros; apply _root_.lowerDarbouxIntegral <;> assumption)) := rfl
#print axioms recovered_7
noncomputable abbrev lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))

                                                                         
                     

noncomputable def recovered_8 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))

                                                                

example : @recovered_8 = (by first | exact @_root_.upperDarbouxIntegral | (apply _root_.upperDarbouxIntegral <;> assumption) | (intros; apply _root_.upperDarbouxIntegral <;> assumption)) := rfl
#print axioms recovered_8
noncomputable abbrev upperDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))

                                                                

def recovered_9 : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

                                                                            
                                                                                 

example : @recovered_9 = (by first | exact @_root_.realRationals | (apply _root_.realRationals <;> assumption) | (intros; apply _root_.realRationals <;> assumption)) := rfl
#print axioms recovered_9
abbrev realRationals : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

                                                                            
                                                                                 

noncomputable def recovered_10 (x : ℝ) : ℝ := by
  classical
  exact if x ∈ realRationals then 1 else 0

                                                            

example : @recovered_10 = (by first | exact @_root_.dirichletFunction | (apply _root_.dirichletFunction <;> assumption) | (intros; apply _root_.dirichletFunction <;> assumption)) := rfl
#print axioms recovered_10
noncomputable abbrev dirichletFunction (x : ℝ) : ℝ := by
  classical
  exact if x ∈ realRationals then 1 else 0

                                                            

lemma recovered_11 (x : ℝ) :
    0 ≤ dirichletFunction x ∧ dirichletFunction x ≤ 1 := by
  first
  | exact _root_.dirichletFunction_bounds
  | exact _root_.dirichletFunction_bounds (x := x)
  | solve | apply _root_.dirichletFunction_bounds <;> assumption
  | solve | symm; apply _root_.dirichletFunction_bounds <;> assumption

#print axioms recovered_11
alias «dirichletFunction_bounds» := recovered_11

lemma recovered_12 (P : IntervalPartition 0 1) (i : Fin P.n) :
    (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∈ realRationals) ∧
      (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∉ realRationals) := by
  classical
  have hlt : P.points (Fin.castSucc i) < P.points i.succ :=
    P.mono (Fin.castSucc_lt_succ (i := i))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqIcc : (q : ℝ) ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
    ⟨le_of_lt hq1, le_of_lt hq2⟩
  have hqmem : (q : ℝ) ∈ realRationals := by
    exact ⟨q, rfl⟩
  obtain ⟨x, hxirr, hx1, hx2⟩ := exists_irrational_btwn hlt
  have hxIcc : x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
    ⟨le_of_lt hx1, le_of_lt hx2⟩
  have hxmem : x ∉ realRationals := by
    simpa [realRationals, Irrational] using hxirr
  exact ⟨⟨(q : ℝ), hqIcc, hqmem⟩, ⟨x, hxIcc, hxmem⟩⟩

#print axioms recovered_12
alias «dirichlet_subinterval_has_rat_irr» := recovered_12

lemma recovered_13 (P : IntervalPartition 0 1) (i : Fin P.n) :
    lowerTag dirichletFunction P i = 0 ∧
      upperTag dirichletFunction P i = 1 := by
  first
  | exact _root_.dirichlet_tags_eq
  | exact _root_.dirichlet_tags_eq (P := P) (i := i)
  | solve | apply _root_.dirichlet_tags_eq <;> assumption
  | solve | symm; apply _root_.dirichlet_tags_eq <;> assumption

#print axioms recovered_13
alias «dirichlet_tags_eq» := recovered_13

lemma recovered_14 (P : IntervalPartition 0 1) :
    (∑ i : Fin P.n, P.delta i) = 1 := by
  first
  | exact _root_.intervalPartition_sum_delta
  | exact _root_.intervalPartition_sum_delta (P := P)
  | solve | apply _root_.intervalPartition_sum_delta <;> assumption
  | solve | symm; apply _root_.intervalPartition_sum_delta <;> assumption

#print axioms recovered_14
alias «intervalPartition_sum_delta» := recovered_14

lemma recovered_15 (P : IntervalPartition 0 1) :
    lowerDarbouxSum dirichletFunction P = 0 ∧
      upperDarbouxSum dirichletFunction P = 1 := by
  first
  | exact _root_.dirichlet_darboux_sums
  | exact _root_.dirichlet_darboux_sums (P := P)
  | solve | apply _root_.dirichlet_darboux_sums <;> assumption
  | solve | symm; apply _root_.dirichlet_darboux_sums <;> assumption

#print axioms recovered_15
alias «dirichlet_darboux_sums» := recovered_15

def recovered_16 : IntervalPartition 0 1 :=
  { n := 1
    points := fun i => (i : ℝ)
    mono := by
      intro i j hij
      exact (Nat.cast_lt.mpr hij)
    left_eq := by
      simp
    right_eq := by
      simp }

                                                                                 

example : @recovered_16 = (by first | exact @_root_.unitIntervalPartition | (apply _root_.unitIntervalPartition <;> assumption) | (intros; apply _root_.unitIntervalPartition <;> assumption)) := rfl
#print axioms recovered_16
abbrev unitIntervalPartition : IntervalPartition 0 1 :=
  { n := 1
    points := fun i => (i : ℝ)
    mono := by
      intro i j hij
      exact (Nat.cast_lt.mpr hij)
    left_eq := by
      simp
    right_eq := by
      simp }

                                                                                 

lemma recovered_17 :
    lowerDarbouxIntegral dirichletFunction 0 1 = 0 := by
  first
  | exact _root_.dirichletFunction_lower_integral
  | solve | apply _root_.dirichletFunction_lower_integral <;> assumption
  | solve | symm; apply _root_.dirichletFunction_lower_integral <;> assumption

#print axioms recovered_17
alias «dirichletFunction_lower_integral» := recovered_17

lemma recovered_18 :
    upperDarbouxIntegral dirichletFunction 0 1 = 1 := by
  first
  | exact _root_.dirichletFunction_upper_integral
  | solve | apply _root_.dirichletFunction_upper_integral <;> assumption
  | solve | symm; apply _root_.dirichletFunction_upper_integral <;> assumption

#print axioms recovered_18
alias «dirichletFunction_upper_integral» := recovered_18

def IntervalPartition.recovered_19 (P Q : IntervalPartition a b) : Prop :=
  Set.range P.points ⊆ Set.range Q.points

                                                                            
                                                                        
                        

example : @IntervalPartition.recovered_19 = (by first | exact @_root_.IntervalPartition.IsRefinement | (apply _root_.IntervalPartition.IsRefinement <;> assumption) | (intros; apply _root_.IntervalPartition.IsRefinement <;> assumption)) := rfl
#print axioms IntervalPartition.recovered_19
abbrev IntervalPartition.IsRefinement (P Q : IntervalPartition a b) : Prop :=
  Set.range P.points ⊆ Set.range Q.points

                                                                            
                                                                        
                        

lemma recovered_20 {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {P Q : IntervalPartition a b} (hPQ : IntervalPartition.IsRefinement P Q) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q ∧
      upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  first
  | exact _root_.lower_upper_sum_refinement
  | exact _root_.lower_upper_sum_refinement (f := f) (a := a) (b := b) (hbound := hbound) (P := P) (Q := Q) (hPQ := hPQ)
  | solve | apply _root_.lower_upper_sum_refinement <;> assumption
  | solve | symm; apply _root_.lower_upper_sum_refinement <;> assumption

#print axioms recovered_20
alias «lower_upper_sum_refinement» := recovered_20

lemma recovered_21 {a b : ℝ} (hab : a ≤ b) :
    Nonempty (IntervalPartition a b) := by
  first
  | exact _root_.intervalPartition_nonempty
  | exact _root_.intervalPartition_nonempty (a := a) (b := b) (hab := hab)
  | solve | apply _root_.intervalPartition_nonempty <;> assumption
  | solve | symm; apply _root_.intervalPartition_nonempty <;> assumption

#print axioms recovered_21
alias «intervalPartition_nonempty» := recovered_21

lemma recovered_22 {a b : ℝ} (P1 P2 : IntervalPartition a b) :
    ∃ Q : IntervalPartition a b,
      IntervalPartition.IsRefinement P1 Q ∧ IntervalPartition.IsRefinement P2 Q := by
  first
  | exact _root_.intervalPartition_common_refinement
  | exact _root_.intervalPartition_common_refinement (a := a) (b := b) (P1 := P1) (P2 := P2)
  | solve | apply _root_.intervalPartition_common_refinement <;> assumption
  | solve | symm; apply _root_.intervalPartition_common_refinement <;> assumption

#print axioms recovered_22
alias «intervalPartition_common_refinement» := recovered_22

lemma recovered_23 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ B := by
  first
  | exact _root_.bounded_of_between
  | exact _root_.bounded_of_between (f := f) (a := a) (b := b) (m := m) (M := M) (hmin := hmin) (hmax := hmax)
  | solve | apply _root_.bounded_of_between <;> assumption
  | solve | symm; apply _root_.bounded_of_between <;> assumption

#print axioms recovered_23
alias «bounded_of_between» := recovered_23

lemma recovered_24 {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P1 P2 : IntervalPartition a b) :
    lowerDarbouxSum f P1 ≤ upperDarbouxSum f P2 := by
  first
  | exact _root_.lower_sum_le_upper_sum_any
  | exact _root_.lower_sum_le_upper_sum_any (f := f) (a := a) (b := b) (m := m) (M := M) (hmin := hmin) (hmax := hmax) (P1 := P1) (P2 := P2)
  | solve | apply _root_.lower_sum_le_upper_sum_any <;> assumption
  | solve | symm; apply _root_.lower_sum_le_upper_sum_any <;> assumption

#print axioms recovered_24
alias «lower_sum_le_upper_sum_any» := recovered_24

lemma recovered_25 {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x)
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ lowerDarbouxIntegral f a b ∧
      lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b ∧
      upperDarbouxIntegral f a b ≤ M * (b - a) := by
  first
  | exact _root_.lower_upper_integral_bounds
  | exact _root_.lower_upper_integral_bounds (f := f) (a := a) (b := b) (m := m) (M := M) (hab := hab) (hmin := hmin) (hmax := hmax)
  | solve | apply _root_.lower_upper_integral_bounds <;> assumption
  | solve | symm; apply _root_.lower_upper_integral_bounds <;> assumption

#print axioms recovered_25
alias «lower_upper_integral_bounds» := recovered_25

def recovered_26 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

                                                                       

example : @recovered_26 = (by first | exact @_root_.RiemannIntegrableOn | (apply _root_.RiemannIntegrableOn <;> assumption) | (intros; apply _root_.RiemannIntegrableOn <;> assumption)) := rfl
#print axioms recovered_26
abbrev RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

                                                                       

def recovered_27 (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | RiemannIntegrableOn f a b}

                                                                             
                                     

example : @recovered_27 = (by first | exact @_root_.riemannIntegrableFunctions | (apply _root_.riemannIntegrableFunctions <;> assumption) | (intros; apply _root_.riemannIntegrableFunctions <;> assumption)) := rfl
#print axioms recovered_27
abbrev riemannIntegrableFunctions (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | RiemannIntegrableOn f a b}

                                                                             
                                     

noncomputable def recovered_28 (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b) : ℝ :=
  by
    classical
                                                                             
                              
    let _ := hf
    exact lowerDarbouxIntegral f a b

                                                                     
                                                                        
                                   

example : @recovered_28 = (by first | exact @_root_.riemannIntegral | (apply _root_.riemannIntegral <;> assumption) | (intros; apply _root_.riemannIntegral <;> assumption)) := rfl
#print axioms recovered_28
noncomputable abbrev riemannIntegral (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b) : ℝ :=
  by
    classical
                                                                             
                              
    let _ := hf
    exact lowerDarbouxIntegral f a b

                                                                     
                                                                        
                                   

lemma recovered_29 {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : RiemannIntegrableOn f a b)
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ riemannIntegral f a b hf ∧
      riemannIntegral f a b hf ≤ M * (b - a) := by
  first
  | exact _root_.riemannIntegral_bounds
  | exact _root_.riemannIntegral_bounds (f := f) (a := a) (b := b) (m := m) (M := M) (hab := hab) (hf := hf) (hmin := hmin) (hmax := hmax)
  | solve | apply _root_.riemannIntegral_bounds <;> assumption
  | solve | symm; apply _root_.riemannIntegral_bounds <;> assumption

#print axioms recovered_29
alias «riemannIntegral_bounds» := recovered_29

lemma recovered_30 (c a b : ℝ) (hab : a ≤ b) :
    ∃ hf : RiemannIntegrableOn (fun _ : ℝ => c) a b,
      riemannIntegral (fun _ : ℝ => c) a b hf = c * (b - a) := by
  first
  | exact _root_.constant_function_riemannIntegral
  | exact _root_.constant_function_riemannIntegral (c := c) (a := a) (b := b) (hab := hab)
  | solve | apply _root_.constant_function_riemannIntegral <;> assumption
  | solve | symm; apply _root_.constant_function_riemannIntegral <;> assumption

#print axioms recovered_30
alias «constant_function_riemannIntegral» := recovered_30

noncomputable def recovered_31 (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x = 1 then (1 : ℝ) / 2 else 0

                                                       

example : @recovered_31 = (by first | exact @_root_.stepFunctionExample | (apply _root_.stepFunctionExample <;> assumption) | (intros; apply _root_.stepFunctionExample <;> assumption)) := rfl
#print axioms recovered_31
noncomputable abbrev stepFunctionExample (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x = 1 then (1 : ℝ) / 2 else 0

                                                       

lemma recovered_32 (x : ℝ) :
    0 ≤ stepFunctionExample x ∧ stepFunctionExample x ≤ 1 := by
  first
  | exact _root_.stepFunctionExample_bounds
  | exact _root_.stepFunctionExample_bounds (x := x)
  | solve | apply _root_.stepFunctionExample_bounds <;> assumption
  | solve | symm; apply _root_.stepFunctionExample_bounds <;> assumption

#print axioms recovered_32
alias «stepFunctionExample_bounds» := recovered_32

noncomputable def recovered_33 (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : IntervalPartition 0 2 :=
  { n := 3
    points := ![0, 1 - ε, 1 + ε, 2]
    mono := by
      refine Fin.strictMono_iff_lt_succ.2 ?_
      intro i
      fin_cases i
      · have h : (0 : ℝ) < 1 - ε := by linarith [hε.2]
        change (0 : ℝ) < 1 - ε
        exact h
      · have h : (1 - ε : ℝ) < 1 + ε := by linarith [hε.1]
        change (1 - ε : ℝ) < 1 + ε
        exact h
      · have h : (1 + ε : ℝ) < 2 := by linarith [hε.2]
        change (1 + ε : ℝ) < 2
        exact h
    left_eq := by
      rfl
    right_eq := by
      rfl }


example : @recovered_33 = (by first | exact @_root_.stepPartition | (apply _root_.stepPartition <;> assumption) | (intros; apply _root_.stepPartition <;> assumption)) := rfl
#print axioms recovered_33
noncomputable abbrev stepPartition (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : IntervalPartition 0 2 :=
  { n := 3
    points := ![0, 1 - ε, 1 + ε, 2]
    mono := by
      refine Fin.strictMono_iff_lt_succ.2 ?_
      intro i
      fin_cases i
      · have h : (0 : ℝ) < 1 - ε := by linarith [hε.2]
        change (0 : ℝ) < 1 - ε
        exact h
      · have h : (1 - ε : ℝ) < 1 + ε := by linarith [hε.1]
        change (1 - ε : ℝ) < 1 + ε
        exact h
      · have h : (1 + ε : ℝ) < 2 := by linarith [hε.2]
        change (1 + ε : ℝ) < 2
        exact h
    left_eq := by
      rfl
    right_eq := by
      rfl }


lemma recovered_34 {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    lowerDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 - ε ∧
      upperDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 + ε := by
  first
  | exact _root_.stepPartition_sums
  | exact _root_.stepPartition_sums (ε := ε) (hε := hε)
  | solve | apply _root_.stepPartition_sums <;> assumption
  | solve | symm; apply _root_.stepPartition_sums <;> assumption

#print axioms recovered_34
alias «stepPartition_sums» := recovered_34

lemma recovered_35 :
    ∃ hf : RiemannIntegrableOn stepFunctionExample 0 2,
      riemannIntegral stepFunctionExample 0 2 hf = 1 := by
  first
  | exact _root_.stepFunctionExample_riemannIntegral
  | solve | apply _root_.stepFunctionExample_riemannIntegral <;> assumption
  | solve | symm; apply _root_.stepFunctionExample_riemannIntegral <;> assumption

#print axioms recovered_35
alias «stepFunctionExample_riemannIntegral» := recovered_35

lemma recovered_36 {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hgap : ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.riemannIntegrable_of_upper_lower_gap
  | exact _root_.riemannIntegrable_of_upper_lower_gap (f := f) (a := a) (b := b) (hbound := hbound) (hgap := hgap)
  | solve | apply _root_.riemannIntegrable_of_upper_lower_gap <;> assumption
  | solve | symm; apply _root_.riemannIntegrable_of_upper_lower_gap <;> assumption

#print axioms recovered_36
alias «riemannIntegrable_of_upper_lower_gap» := recovered_36

lemma recovered_37 {b : ℝ} (hb : 0 < b) :
    RiemannIntegrableOn (fun x : ℝ => 1 / (1 + x)) 0 b := by
  first
  | exact _root_.reciprocal_integrable_on_interval
  | exact _root_.reciprocal_integrable_on_interval (b := b) (hb := hb)
  | solve | apply _root_.reciprocal_integrable_on_interval <;> assumption
  | solve | symm; apply _root_.reciprocal_integrable_on_interval <;> assumption

#print axioms recovered_37
alias «reciprocal_integrable_on_interval» := recovered_37
end Section01
end Chap05



end Recovery_F_f5f74773ffa7d1c6d577bb51
