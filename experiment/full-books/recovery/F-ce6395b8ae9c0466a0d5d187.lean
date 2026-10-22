import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_19
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import ReasLib.Analysis.Optimization.TotalVariation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ce6395b8ae9c0466a0d5d187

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

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Em" => EuclideanSpace ℝ (Fin (n - 1))

                                                                                          
                                       

                                                        
                                                                            
                                                                                            
                   
                                                                                           
                                                                           

                                                                                               
                                                                                          
                                                                                            
                                                                                  

                                                                                        
                                                                   

def recovered_0 :
    (n : ℕ) → Matrix (Fin (n - 1)) (Fin n) ℝ
  | 0 => fun i ↦ i.elim0
  | _ + 1 => fun i j ↦
      if j = i.castSucc then (1 : ℝ)
      else if j = i.succ then (-1 : ℝ)
      else 0

                                                                                          
                              

example : @recovered_0 = (by first | exact @_root_.one_dimensional_total_variation_difference_matrix | (apply _root_.one_dimensional_total_variation_difference_matrix <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_difference_matrix <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    one_dimensional_total_variation_difference_matrix (n + 1) i j =
      if j = i.castSucc then (1 : ℝ)
      else if j = i.succ then (-1 : ℝ)
      else 0 := by
  first
  | exact _root_.one_dimensional_total_variation_difference_matrix_apply
  | exact _root_.one_dimensional_total_variation_difference_matrix_apply (n := n) (i := i) (j := j)
  | solve | apply _root_.one_dimensional_total_variation_difference_matrix_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_difference_matrix_apply <;> assumption

#print axioms recovered_1
alias «one_dimensional_total_variation_difference_matrix_apply» := recovered_1

def recovered_2 (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (one_dimensional_total_variation_difference_matrix n).toEuclideanLin


example : @recovered_2 = (by first | exact @_root_.one_dimensional_total_variation_difference_operator | (apply _root_.one_dimensional_total_variation_difference_operator <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_difference_operator <;> assumption)) := rfl
#print axioms recovered_2

                                                                                           
            
set_option quotPrecheck false in

                                                                                         
                                                       

@[simp] theorem recovered_3
    (n : ℕ) :
    D[n] =
      (one_dimensional_total_variation_difference_matrix n).toEuclideanLin := by
  first
  | exact _root_.one_dimensional_total_variation_difference_operator_eq
  | exact _root_.one_dimensional_total_variation_difference_operator_eq (n := n)
  | solve | apply _root_.one_dimensional_total_variation_difference_operator_eq <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_difference_operator_eq <;> assumption

#print axioms recovered_3
alias «one_dimensional_total_variation_difference_operator_eq» := recovered_3

@[simp] theorem recovered_4
    (n : ℕ) :
    Dᵀ[n] = (one_dimensional_total_variation_difference_matrix n).transpose.toEuclideanLin := by
  first
  | exact _root_.one_dimensional_total_variation_difference_operator_adjoint_eq_transpose
  | exact _root_.one_dimensional_total_variation_difference_operator_adjoint_eq_transpose (n := n)
  | solve | apply _root_.one_dimensional_total_variation_difference_operator_adjoint_eq_transpose <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_difference_operator_adjoint_eq_transpose <;> assumption

#print axioms recovered_4
alias «one_dimensional_total_variation_difference_operator_adjoint_eq_transpose» := recovered_4

private theorem recovered_5
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (∑ j : Fin (n + 1),
      (if j = i.castSucc then (1 : ℝ) else if j = i.succ then (-1 : ℝ) else 0) * x.ofLp j) =
        x.ofLp i.castSucc - x.ofLp i.succ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_difference_row_sum")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_difference_row_sum") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_difference_row_sum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_difference_row_sum") <;> assumption

#print axioms recovered_5
alias «one_dimensional_total_variation_difference_row_sum» := recovered_5

@[simp] theorem recovered_6
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    D[n + 1] x i = x i.castSucc - x i.succ := by
  first
  | exact _root_.one_dimensional_total_variation_difference_operator_apply
  | exact _root_.one_dimensional_total_variation_difference_operator_apply (x := x) (i := i)
  | solve | apply _root_.one_dimensional_total_variation_difference_operator_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_difference_operator_apply <;> assumption

#print axioms recovered_6
alias «one_dimensional_total_variation_difference_operator_apply» := recovered_6

private theorem recovered_7 (e : Fin (n - 1)) :
    (n - 1) + 1 = n := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_edge_bound_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_edge_bound_eq") (e := e)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_edge_bound_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.TotalVariation.0.one_dimensional_total_variation_edge_bound_eq") <;> assumption

#print axioms recovered_7
alias «one_dimensional_total_variation_edge_bound_eq» := recovered_7

def recovered_8 (e : Fin (n - 1)) : Fin n :=
  e.castSucc.cast (one_dimensional_total_variation_edge_bound_eq e)

                                                                                                
            

example : @recovered_8 = (by first | exact @_root_.one_dimensional_total_variation_edge_left | (apply _root_.one_dimensional_total_variation_edge_left <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_edge_left <;> assumption)) := rfl
#print axioms recovered_8

def recovered_9 (e : Fin (n - 1)) : Fin n :=
  e.succ.cast (one_dimensional_total_variation_edge_bound_eq e)

                                                   

example : @recovered_9 = (by first | exact @_root_.one_dimensional_total_variation_edge_right | (apply _root_.one_dimensional_total_variation_edge_right <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_edge_right <;> assumption)) := rfl
#print axioms recovered_9

@[simp] theorem recovered_10 (e : Fin (n - 1)) :
    (one_dimensional_total_variation_edge_left e).1 = e.1 := by
  first
  | exact _root_.one_dimensional_total_variation_edge_left_val
  | exact _root_.one_dimensional_total_variation_edge_left_val (e := e)
  | solve | apply _root_.one_dimensional_total_variation_edge_left_val <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_edge_left_val <;> assumption

#print axioms recovered_10
alias «one_dimensional_total_variation_edge_left_val» := recovered_10

@[simp] theorem recovered_11 (e : Fin (n - 1)) :
    (one_dimensional_total_variation_edge_right e).1 = e.1 + 1 := by
  first
  | exact _root_.one_dimensional_total_variation_edge_right_val
  | exact _root_.one_dimensional_total_variation_edge_right_val (e := e)
  | solve | apply _root_.one_dimensional_total_variation_edge_right_val <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_edge_right_val <;> assumption

#print axioms recovered_11
alias «one_dimensional_total_variation_edge_right_val» := recovered_11

@[simp] theorem recovered_12
    (x : En) (e : Fin (n - 1)) :
    D[n] x e = x (one_dimensional_total_variation_edge_left e) -
      x (one_dimensional_total_variation_edge_right e) := by
  first
  | exact _root_.one_dimensional_total_variation_difference_operator_apply_edge
  | exact _root_.one_dimensional_total_variation_difference_operator_apply_edge (x := x) (e := e)
  | solve | apply _root_.one_dimensional_total_variation_difference_operator_apply_edge <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_difference_operator_apply_edge <;> assumption

#print axioms recovered_12
alias «one_dimensional_total_variation_difference_operator_apply_edge» := recovered_12

def recovered_13 (x : En) : ℝ :=
  ‖D[n] x‖₁

                                                                                                  
                    
                                                                                                
               

example : @recovered_13 = (by first | exact @_root_.one_dimensional_total_variation | (apply _root_.one_dimensional_total_variation <;> assumption) | (intros; apply _root_.one_dimensional_total_variation <;> assumption)) := rfl
#print axioms recovered_13

theorem recovered_14 (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation x =
      ∑ i : Fin n, |x i.castSucc - x i.succ| := by
  first
  | exact _root_.one_dimensional_total_variation_def
  | exact _root_.one_dimensional_total_variation_def (x := x)
  | solve | apply _root_.one_dimensional_total_variation_def <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_def <;> assumption

#print axioms recovered_14
alias «one_dimensional_total_variation_def» := recovered_14

abbrev recovered_15
    (d : En) (lam : PosReal) : En → EReal :=
  denoising_problem_objective d
    (fun y : Em ↦ ↑((lam : ℝ) * ‖y‖₁))
    D[n]

                       
                                                                                               
                                                                 
                                                                                          
                                                              

example : @recovered_15 = (by first | exact @_root_.one_dimensional_total_variation_denoising_objective | (apply _root_.one_dimensional_total_variation_denoising_objective <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_denoising_objective <;> assumption)) := rfl
#print axioms recovered_15

@[simp] theorem recovered_16
    (d x : En) (lam : PosReal) :
    one_dimensional_total_variation_denoising_objective d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        ↑((lam : ℝ) * one_dimensional_total_variation x) := by
  first
  | exact _root_.one_dimensional_total_variation_denoising_objective_apply
  | exact _root_.one_dimensional_total_variation_denoising_objective_apply (d := d) (x := x) (lam := lam)
  | solve | apply _root_.one_dimensional_total_variation_denoising_objective_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_denoising_objective_apply <;> assumption

#print axioms recovered_16
alias «one_dimensional_total_variation_denoising_objective_apply» := recovered_16
end


end


end Recovery_F_ce6395b8ae9c0466a0d5d187
