import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_24
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_da8641b97231672f91fe16f6






                                                                               

noncomputable section

open InnerProductSpace (toDualMap)
open Matrix
open WithLp (ofLp toLp)
open scoped BigOperators

section

variable {m n p : ℕ}

local notation "PerturbationSpace" =>
  EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)

                                                                                          
                                                                                        
                                                                                
                                                                                              
                                                                                        
                                                                                           
                              
                                                                                                    
                                                                                 
                               
recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall strongDualSubdifferential
recall value_function_feasible_set
recall value_function

                                                                                       
                                                                                                 
  

def recovered_0
    (X : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) :
    Set (Fin n → ℝ) :=
  {x | x ∈ X ∧ (∀ i : Fin m, g i x ≤ 0) ∧ A *ᵥ x + b = 0}

                                                                                                
                                                                          

example : @recovered_0 = (by first | exact @_root_.primalFeasibleSet | (apply _root_.primalFeasibleSet <;> assumption) | (intros; apply _root_.primalFeasibleSet <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (X : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (x : Fin n → ℝ) :
    x ∈ primalFeasibleSet X g A b ↔
      x ∈ X ∧ (∀ i : Fin m, g i x ≤ 0) ∧ A *ᵥ x + b = 0 := by
  first
  | exact _root_.mem_primalFeasibleSet
  | exact _root_.mem_primalFeasibleSet (X := X) (g := g) (A := A) (b := b) (x := x)
  | solve | apply _root_.mem_primalFeasibleSet <;> assumption
  | solve | symm; apply _root_.mem_primalFeasibleSet <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (X : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (x : Fin n → ℝ) :
    toLp 2 x ∈
        value_function_feasible_set
          (toLp 2 '' X)
          (fun i x ↦ g i (ofLp x))
          A.toEuclideanLin
          (toLp 2 b)
          0
          0 ↔
      x ∈ primalFeasibleSet X g A b := by
  first
  | exact _root_.toLp_mem_value_function_feasible_set_zero_iff
  | exact _root_.toLp_mem_value_function_feasible_set_zero_iff (X := X) (g := g) (A := A) (b := b) (x := x)
  | solve | apply _root_.toLp_mem_value_function_feasible_set_zero_iff <;> assumption
  | solve | symm; apply _root_.toLp_mem_value_function_feasible_set_zero_iff <;> assumption

#print axioms recovered_2

def recovered_3
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (y : Fin m → ℝ) (z : Fin p → ℝ) : EReal :=
  sInf ((fun x : Fin n → ℝ ↦
    if ∀ i : Fin m, g i x ≠ ⊤ then
      f x +
        ∑ i : Fin m, (((y i : ℝ) : EReal) * g i x) +
        ∑ j : Fin p, ((z j * (A *ᵥ x + b) j : ℝ) : EReal)
    else
      ⊤) '' X)

                                                                                

example : @recovered_3 = (by first | exact @_root_.lagrangianDualObjective | (apply _root_.lagrangianDualObjective <;> assumption) | (intros; apply _root_.lagrangianDualObjective <;> assumption)) := rfl
#print axioms recovered_3

def recovered_4
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) :
    Set EReal :=
  {q | ∃ y : Fin m → ℝ, ∃ z : Fin p → ℝ,
      (∀ i : Fin m, 0 ≤ y i) ∧ lagrangianDualObjective X f g A b y z = q}

                                                                                                  
                                                                          

example : @recovered_4 = (by first | exact @_root_.dualObjectiveValues | (apply _root_.dualObjectiveValues <;> assumption) | (intros; apply _root_.dualObjectiveValues <;> assumption)) := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (q : EReal) :
    q ∈ dualObjectiveValues X f g A b ↔
      ∃ y : Fin m → ℝ, ∃ z : Fin p → ℝ,
        (∀ i : Fin m, 0 ≤ y i) ∧ lagrangianDualObjective X f g A b y z = q := by
  first
  | exact _root_.mem_dualObjectiveValues
  | exact _root_.mem_dualObjectiveValues (X := X) (f := f) (g := g) (A := A) (b := b) (q := q)
  | solve | apply _root_.mem_dualObjectiveValues <;> assumption
  | solve | symm; apply _root_.mem_dualObjectiveValues <;> assumption

#print axioms recovered_5

def recovered_6
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) (fOpt : ℝ) : Prop :=
  IsGLB (f '' primalFeasibleSet X g A b) (fOpt : EReal)

                                                                                              
                                                        

example : @recovered_6 = (by first | exact @_root_.IsPrimalOptimalValue | (apply _root_.IsPrimalOptimalValue <;> assumption) | (intros; apply _root_.IsPrimalOptimalValue <;> assumption)) := rfl
#print axioms recovered_6

@[simp] theorem recovered_7
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) (fOpt : ℝ) :
    IsPrimalOptimalValue X f g A b fOpt ↔
      IsGLB (f '' primalFeasibleSet X g A b) (fOpt : EReal) := by
  first
  | exact _root_.isPrimalOptimalValue_iff
  | exact _root_.isPrimalOptimalValue_iff (X := X) (f := f) (g := g) (A := A) (b := b) (fOpt := fOpt)
  | solve | apply _root_.isPrimalOptimalValue_iff <;> assumption
  | solve | symm; apply _root_.isPrimalOptimalValue_iff <;> assumption

#print axioms recovered_7

def recovered_8
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (qOpt : ℝ) (y : Fin m → ℝ) (z : Fin p → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ y i) ∧
    lagrangianDualObjective X f g A b y z = (qOpt : EReal) ∧
    IsLUB (dualObjectiveValues X f g A b) (qOpt : EReal)

                                                                                            
                                                                                             

example : @recovered_8 = (by first | exact @_root_.IsDualOptimalSolution | (apply _root_.IsDualOptimalSolution <;> assumption) | (intros; apply _root_.IsDualOptimalSolution <;> assumption)) := rfl
#print axioms recovered_8

@[simp] theorem recovered_9
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (qOpt : ℝ) (y : Fin m → ℝ) (z : Fin p → ℝ) :
    IsDualOptimalSolution X f g A b qOpt y z ↔
      (∀ i : Fin m, 0 ≤ y i) ∧
        lagrangianDualObjective X f g A b y z = (qOpt : EReal) ∧
        IsLUB (dualObjectiveValues X f g A b) (qOpt : EReal) := by
  first
  | exact _root_.isDualOptimalSolution_iff
  | exact _root_.isDualOptimalSolution_iff (X := X) (f := f) (g := g) (A := A) (b := b) (qOpt := qOpt) (y := y) (z := z)
  | solve | apply _root_.isDualOptimalSolution_iff <;> assumption
  | solve | symm; apply _root_.isDualOptimalSolution_iff <;> assumption

#print axioms recovered_9

abbrev recovered_10
    (X : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → EReal)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) :
    PerturbationSpace → EReal :=
  value_function
    (toLp 2 '' X)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ f (ofLp x))
    (fun i x ↦ g i (ofLp x))
    A.toEuclideanLin
    (toLp 2 b)

                                                                                             
                                  

example : @recovered_10 = (by first | exact @_root_.valueFunction | (apply _root_.valueFunction <;> assumption) | (intros; apply _root_.valueFunction <;> assumption)) := rfl
#print axioms recovered_10

abbrev recovered_11 (y : Fin m → ℝ) (z : Fin p → ℝ) :
    StrongDual ℝ PerturbationSpace :=
  ContinuousLinearMap.coprod
    (toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (toLp 2 (-y)))
    (toDualMap ℝ (EuclideanSpace ℝ (Fin p)) (toLp 2 (-z)))


example : @recovered_11 = (by first | exact @_root_.negPerturbationDualPair | (apply _root_.negPerturbationDualPair <;> assumption) | (intros; apply _root_.negPerturbationDualPair <;> assumption)) := rfl
#print axioms recovered_11
section Theorem_3_24

variable
  (X : Set (Fin n → ℝ))
  (f : (Fin n → ℝ) → EReal)
  (g : Fin m → (Fin n → ℝ) → EReal)
  (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
  (fOpt : ℝ)

                                                                                               
                 

lemma recovered_12
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt) :
    valueFunction X f g A b (0 : PerturbationSpace) = (fOpt : EReal) := by
  first
  | exact _root_.valueFunction_zero_eq_primalOptimalValue
  | exact _root_.valueFunction_zero_eq_primalOptimalValue (hPrimal := hPrimal)
  | solve | apply _root_.valueFunction_zero_eq_primalOptimalValue <;> assumption
  | solve | symm; apply _root_.valueFunction_zero_eq_primalOptimalValue <;> assumption

#print axioms recovered_12

lemma recovered_13
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) :
    ((negPerturbationDualPair y z) (u, t) : ℝ) =
      -∑ i : Fin m, y i * u i - ∑ j : Fin p, z j * t j := by
  first
  | exact _root_.negPerturbationDualPair_apply
  | exact _root_.negPerturbationDualPair_apply (y := y) (z := z) (u := u) (t := t)
  | solve | apply _root_.negPerturbationDualPair_apply <;> assumption
  | solve | symm; apply _root_.negPerturbationDualPair_apply <;> assumption

#print axioms recovered_13

lemma recovered_14
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hDual : IsDualOptimalSolution X f g A b fOpt y z)
    {u : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈
      value_function_feasible_set
        (toLp 2 '' X)
        (fun i x ↦ g i (ofLp x))
        A.toEuclideanLin
        (toLp 2 b)
        u
        t) :
    ((fOpt : EReal) + (((negPerturbationDualPair y z) (u, t) : ℝ) : EReal))
      ≤ f (ofLp x) := by
  first
  | exact _root_.dualLowerBoundAtValueFunctionFeasiblePoint
  | exact _root_.dualLowerBoundAtValueFunctionFeasiblePoint (y := y) (z := z) (hDual := hDual) (u := u) (t := t) (x := x) (hx := hx)
  | solve | apply _root_.dualLowerBoundAtValueFunctionFeasiblePoint <;> assumption
  | solve | symm; apply _root_.dualLowerBoundAtValueFunctionFeasiblePoint <;> assumption

#print axioms recovered_14

lemma recovered_15
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (i : Fin m) :
    ((negPerturbationDualPair y z) (toLp 2 (Pi.single i 1), 0) : ℝ) = -y i := by
  first
  | exact _root_.negPerturbationDualPair_single_apply
  | exact _root_.negPerturbationDualPair_single_apply (y := y) (z := z) (i := i)
  | solve | apply _root_.negPerturbationDualPair_single_apply <;> assumption
  | solve | symm; apply _root_.negPerturbationDualPair_single_apply <;> assumption

#print axioms recovered_15

lemma recovered_16
    (x : Fin n → ℝ)
    (hxX : x ∈ X)
    (hTop : ∀ i : Fin m, g i x ≠ ⊤)
    (hBot : ∀ i : Fin m, g i x ≠ ⊥) :
    valueFunction X f g A b
        (toLp 2 (fun i ↦ (g i x).toReal), toLp 2 (A *ᵥ x + b)) ≤ f x := by
  first
  | exact _root_.valueFunction_le_selfPerturbationSlice
  | exact _root_.valueFunction_le_selfPerturbationSlice (x := x) (hxX := hxX) (hTop := hTop) (hBot := hBot)
  | solve | apply _root_.valueFunction_le_selfPerturbationSlice <;> assumption
  | solve | symm; apply _root_.valueFunction_le_selfPerturbationSlice <;> assumption

#print axioms recovered_16

lemma recovered_17
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hSub :
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace))) :
    ∀ perturb : PerturbationSpace,
      (fOpt : EReal) + (((negPerturbationDualPair y z perturb : ℝ) : EReal)) ≤
        valueFunction X f g A b perturb := by
  first
  | exact _root_.primalOptimalValue_add_pairing_le_valueFunction_of_subdifferentialZero
  | exact _root_.primalOptimalValue_add_pairing_le_valueFunction_of_subdifferentialZero (y := y) (z := z) (hPrimal := hPrimal) (hSub := hSub)
  | solve | apply _root_.primalOptimalValue_add_pairing_le_valueFunction_of_subdifferentialZero <;> assumption
  | solve | symm; apply _root_.primalOptimalValue_add_pairing_le_valueFunction_of_subdifferentialZero <;> assumption

#print axioms recovered_17

lemma recovered_18
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hSub :
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace))) :
    ∀ i : Fin m, 0 ≤ y i := by
  first
  | exact _root_.multiplierNonneg_of_mem_subdifferentialValueFunctionZero
  | exact _root_.multiplierNonneg_of_mem_subdifferentialValueFunctionZero (y := y) (z := z) (hPrimal := hPrimal) (hSub := hSub)
  | solve | apply _root_.multiplierNonneg_of_mem_subdifferentialValueFunctionZero <;> assumption
  | solve | symm; apply _root_.multiplierNonneg_of_mem_subdifferentialValueFunctionZero <;> assumption

#print axioms recovered_18

lemma recovered_19
    (y : Fin m → ℝ) (x : Fin n → ℝ)
    (hTop : ∀ i : Fin m, g i x ≠ ⊤)
    (hBot : ∀ i : Fin m, g i x ≠ ⊥) :
    ∑ i : Fin m, (((y i : ℝ) : EReal) * g i x) =
      ((∑ i : Fin m, y i * (g i x).toReal) : EReal) := by
  first
  | exact _root_.finiteConstraintWeightedSum_eq_toRealWeightedSum
  | exact _root_.finiteConstraintWeightedSum_eq_toRealWeightedSum (y := y) (x := x) (hTop := hTop) (hBot := hBot)
  | solve | apply _root_.finiteConstraintWeightedSum_eq_toRealWeightedSum <;> assumption
  | solve | symm; apply _root_.finiteConstraintWeightedSum_eq_toRealWeightedSum <;> assumption

#print axioms recovered_19

lemma recovered_20
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (x : Fin n → ℝ) (hxX : x ∈ X)
    (hTop : ∀ i : Fin m, g i x ≠ ⊤)
    (hBot : ∀ i : Fin m, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hSub :
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace))) :
    (fOpt : EReal) ≤
      f x + ∑ i : Fin m, (((y i : ℝ) : EReal) * g i x) +
        ∑ j : Fin p, ((z j * (A *ᵥ x + b) j : ℝ) : EReal) := by
  first
  | exact _root_.primalOptimalValue_le_lagrangianFiniteBranch_of_mem_subdifferentialZero
  | exact _root_.primalOptimalValue_le_lagrangianFiniteBranch_of_mem_subdifferentialZero (y := y) (z := z) (x := x) (hxX := hxX) (hTop := hTop) (hBot := hBot) (hPrimal := hPrimal) (hSub := hSub)
  | solve | apply _root_.primalOptimalValue_le_lagrangianFiniteBranch_of_mem_subdifferentialZero <;> assumption
  | solve | symm; apply _root_.primalOptimalValue_le_lagrangianFiniteBranch_of_mem_subdifferentialZero <;> assumption

#print axioms recovered_20

lemma recovered_21
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hSub :
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace))) :
    (fOpt : EReal) ≤ lagrangianDualObjective X f g A b y z := by
  first
  | exact _root_.primalOptimalValue_le_lagrangianDualObjective_of_subdifferentialZero
  | exact _root_.primalOptimalValue_le_lagrangianDualObjective_of_subdifferentialZero (y := y) (z := z) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hSub := hSub)
  | solve | apply _root_.primalOptimalValue_le_lagrangianDualObjective_of_subdifferentialZero <;> assumption
  | solve | symm; apply _root_.primalOptimalValue_le_lagrangianDualObjective_of_subdifferentialZero <;> assumption

#print axioms recovered_21

lemma recovered_22
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDual : IsDualOptimalSolution X f g A b fOpt y z) :
    negPerturbationDualPair y z ∈
      ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace)) := by
  first
  | exact _root_.dualOptimalSolution_mem_subdifferentialValueFunctionZero
  | exact _root_.dualOptimalSolution_mem_subdifferentialValueFunctionZero (y := y) (z := z) (hPrimal := hPrimal) (hDual := hDual)
  | solve | apply _root_.dualOptimalSolution_mem_subdifferentialValueFunctionZero <;> assumption
  | solve | symm; apply _root_.dualOptimalSolution_mem_subdifferentialValueFunctionZero <;> assumption

#print axioms recovered_22

lemma recovered_23
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDualExists : ∃ y' : Fin m → ℝ, ∃ z' : Fin p → ℝ,
      IsDualOptimalSolution X f g A b fOpt y' z')
    (hSub :
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace))) :
    IsDualOptimalSolution X f g A b fOpt y z := by
  first
  | exact _root_.dualOptimalSolution_of_mem_subdifferentialValueFunctionZero
  | exact _root_.dualOptimalSolution_of_mem_subdifferentialValueFunctionZero (y := y) (z := z) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDualExists := hDualExists) (hSub := hSub)
  | solve | apply _root_.dualOptimalSolution_of_mem_subdifferentialValueFunctionZero <;> assumption
  | solve | symm; apply _root_.dualOptimalSolution_of_mem_subdifferentialValueFunctionZero <;> assumption

#print axioms recovered_23

theorem recovered_24
    (hX_nonempty : X.Nonempty)
    (hX : Convex ℝ X)
    (hf : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDualExists : ∃ y : Fin m → ℝ, ∃ z : Fin p → ℝ, IsDualOptimalSolution X f g A b fOpt y z)
    :
    IsProperExtendedRealFunction (valueFunction X f g A b) := by
  first
  | exact _root_.valueFunction_isProper_of_dualOptimalSolution_exists
  | exact _root_.valueFunction_isProper_of_dualOptimalSolution_exists (hX_nonempty := hX_nonempty) (hX := hX) (hf := hf) (hf_ne_bot := hf_ne_bot) (hg := hg) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDualExists := hDualExists)
  | solve | apply _root_.valueFunction_isProper_of_dualOptimalSolution_exists <;> assumption
  | solve | symm; apply _root_.valueFunction_isProper_of_dualOptimalSolution_exists <;> assumption

#print axioms recovered_24

theorem recovered_25
    (hX_nonempty : X.Nonempty)
    (hX : Convex ℝ X)
    (hf : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDualExists : ∃ y : Fin m → ℝ, ∃ z : Fin p → ℝ, IsDualOptimalSolution X f g A b fOpt y z)
    :
    is_convex_function (valueFunction X f g A b) := by
  first
  | exact _root_.valueFunction_is_convex_of_convex_primal_problem
  | exact _root_.valueFunction_is_convex_of_convex_primal_problem (hX_nonempty := hX_nonempty) (hX := hX) (hf := hf) (hf_ne_bot := hf_ne_bot) (hg := hg) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDualExists := hDualExists)
  | solve | apply _root_.valueFunction_is_convex_of_convex_primal_problem <;> assumption
  | solve | symm; apply _root_.valueFunction_is_convex_of_convex_primal_problem <;> assumption

#print axioms recovered_25

theorem recovered_26
    (y : Fin m → ℝ) (z : Fin p → ℝ)
    (hX_nonempty : X.Nonempty)
    (hX : Convex ℝ X)
    (hf : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDualExists : ∃ y' : Fin m → ℝ, ∃ z' : Fin p → ℝ, IsDualOptimalSolution X f g A b fOpt y' z')
    :
    IsDualOptimalSolution X f g A b fOpt y z ↔
      negPerturbationDualPair y z ∈
        ∂ₛ(valueFunction X f g A b)((0 : PerturbationSpace)) := by
  first
  | exact _root_.isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero
  | exact _root_.isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero (y := y) (z := z) (hX_nonempty := hX_nonempty) (hX := hX) (hf := hf) (hf_ne_bot := hf_ne_bot) (hg := hg) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDualExists := hDualExists)
  | solve | apply _root_.isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero <;> assumption
  | solve | symm; apply _root_.isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero <;> assumption

#print axioms recovered_26
end Theorem_3_24

end


end


end Recovery_F_da8641b97231672f91fe16f6
