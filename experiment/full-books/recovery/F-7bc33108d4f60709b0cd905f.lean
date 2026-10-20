import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_15
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Optimization.FixedIteration
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7bc33108d4f60709b0cd905f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








                                                                               

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

  
                                                                                              
                                                                                                  
                                                                                                  
                                                   
                                             

                                                                                                
                                                                                              
                                                                                            
                                                                                           
                                                                                              
                                                                                          
                                                     

                                                                                    

def recovered_0 (α β : ℝ) (t : ι → ℝ) : ℝ :=
  (α + β * ∑ k, (t k) ^ 2) / ∑ k, t k

                                                                       

example : @recovered_0 = (by first | exact @_root_.fixed_iteration_objective | (apply _root_.fixed_iteration_objective <;> assumption) | (intros; apply _root_.fixed_iteration_objective <;> assumption)) := rfl
#print axioms recovered_0
abbrev fixed_iteration_objective (α β : ℝ) (t : ι → ℝ) : ℝ :=
  (α + β * ∑ k, (t k) ^ 2) / ∑ k, t k

                                                                       

def recovered_1 (ι : Type*) [Fintype ι] (α β : ℝ) : ι → ℝ :=
  fun _ ↦ Real.sqrt (α / (β * Fintype.card ι))

                                                                                       
                                                                          
                    

example : @recovered_1 = (by first | exact @_root_.fixed_iteration_uniform_steps | (apply _root_.fixed_iteration_uniform_steps <;> assumption) | (intros; apply _root_.fixed_iteration_uniform_steps <;> assumption)) := rfl
#print axioms recovered_1
abbrev fixed_iteration_uniform_steps (ι : Type*) [Fintype ι] (α β : ℝ) : ι → ℝ :=
  fun _ ↦ Real.sqrt (α / (β * Fintype.card ι))

                                                                                       
                                                                          
                    

theorem recovered_2 (α β : ℝ) :
    fixed_iteration_uniform_steps ι α β = fun _ ↦ Real.sqrt (α / (β * Fintype.card ι)) := by
  first
  | exact _root_.fixed_iteration_uniform_steps_eq_const
  | exact _root_.fixed_iteration_uniform_steps_eq_const (α := α) (β := β)
  | solve | apply _root_.fixed_iteration_uniform_steps_eq_const <;> assumption
  | solve | symm; apply _root_.fixed_iteration_uniform_steps_eq_const <;> assumption

#print axioms recovered_2
alias «fixed_iteration_uniform_steps_eq_const» := recovered_2

@[simp] theorem recovered_3
    (α β : ℝ) (i : ι) :
    fixed_iteration_uniform_steps ι α β i = Real.sqrt (α / (β * Fintype.card ι)) := by
  first
  | exact _root_.fixed_iteration_uniform_steps_apply
  | exact _root_.fixed_iteration_uniform_steps_apply (α := α) (β := β) (i := i)
  | solve | apply _root_.fixed_iteration_uniform_steps_apply <;> assumption
  | solve | symm; apply _root_.fixed_iteration_uniform_steps_apply <;> assumption

#print axioms recovered_3
alias «fixed_iteration_uniform_steps_apply» := recovered_3

theorem recovered_4
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ i : ι, 0 < fixed_iteration_uniform_steps ι α β i := by
  first
  | exact _root_.fixed_iteration_uniform_steps_pos
  | exact _root_.fixed_iteration_uniform_steps_pos (α := α) (β := β) (hα := hα) (hβ := hβ)
  | solve | apply _root_.fixed_iteration_uniform_steps_pos <;> assumption
  | solve | symm; apply _root_.fixed_iteration_uniform_steps_pos <;> assumption

#print axioms recovered_4
alias «fixed_iteration_uniform_steps_pos» := recovered_4

lemma recovered_5
    [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    0 < ∑ i, t i := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
                                                        
  have hi0 : t i0 ≤ ∑ i, t i := by
    simpa using Finset.single_le_sum (fun i _ ↦ le_of_lt (ht i)) (by simp)
  exact lt_of_lt_of_le (ht i0) hi0
#print axioms recovered_5
alias «sum_pos_of_pos» := recovered_5

lemma recovered_6
    [Nonempty ι] {α β : ℝ} (hβ : 0 < β) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    let S := ∑ i, t i
    let n : ℝ := Fintype.card ι
    fixed_iteration_objective α β t ≥ α / S + (β / n) * S := by
  first
  | exact _root_.fixedIterationObjectiveGeReducedObjective
  | exact _root_.fixedIterationObjectiveGeReducedObjective (α := α) (β := β) (hβ := hβ) (t := t) (ht := ht)
  | solve | apply _root_.fixedIterationObjectiveGeReducedObjective <;> assumption
  | solve | symm; apply _root_.fixedIterationObjectiveGeReducedObjective <;> assumption

#print axioms recovered_6
alias «fixedIterationObjectiveGeReducedObjective» := recovered_6

lemma recovered_7
    [Nonempty ι] {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    let n : ℝ := Fintype.card ι
    α / s + (β / n) * s ≥ 2 * Real.sqrt (α * β / n) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.FixedIteration.0.fixedIterationReducedObjectiveGeOptimalValue")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.FixedIteration.0.fixedIterationReducedObjectiveGeOptimalValue") (α := α) (β := β) (s := s) (hα := hα) (hβ := hβ) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.FixedIteration.0.fixedIterationReducedObjectiveGeOptimalValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.FixedIteration.0.fixedIterationReducedObjectiveGeOptimalValue") <;> assumption

#print axioms recovered_7
alias «fixedIterationReducedObjectiveGeOptimalValue» := recovered_7

lemma recovered_8
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι) := by
  first
  | exact _root_.fixed_iteration_objective_uniform_step_value
  | exact _root_.fixed_iteration_objective_uniform_step_value (α := α) (β := β) (hα := hα) (hβ := hβ)
  | solve | apply _root_.fixed_iteration_objective_uniform_step_value <;> assumption
  | solve | symm; apply _root_.fixed_iteration_objective_uniform_step_value <;> assumption

#print axioms recovered_8
alias «fixedIterationUniformObjectiveEqOptimalValue» := recovered_8

theorem recovered_9
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMinOn (fixed_iteration_objective α β)
      {t : ι → ℝ | ∀ i, 0 < t i}
      (fixed_iteration_uniform_steps ι α β) := by
  first
  | exact _root_.fixed_iteration_objective_minimized_by_uniform_steps
  | exact _root_.fixed_iteration_objective_minimized_by_uniform_steps (α := α) (β := β) (hα := hα) (hβ := hβ)
  | solve | apply _root_.fixed_iteration_objective_minimized_by_uniform_steps <;> assumption
  | solve | symm; apply _root_.fixed_iteration_objective_minimized_by_uniform_steps <;> assumption

#print axioms recovered_9
alias «fixed_iteration_objective_minimized_by_uniform_steps» := recovered_9

theorem recovered_10
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι) := by
  first
  | exact _root_.fixed_iteration_objective_uniform_step_value
  | exact _root_.fixed_iteration_objective_uniform_step_value (α := α) (β := β) (hα := hα) (hβ := hβ)
  | solve | apply _root_.fixed_iteration_objective_uniform_step_value <;> assumption
  | solve | symm; apply _root_.fixed_iteration_objective_uniform_step_value <;> assumption

#print axioms recovered_10
alias «fixed_iteration_objective_uniform_step_value» := recovered_10
end


end


end Recovery_F_7bc33108d4f60709b0cd905f
