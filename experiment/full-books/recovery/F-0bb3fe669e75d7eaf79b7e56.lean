import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_19
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0bb3fe669e75d7eaf79b7e56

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

local notation "En" => EuclideanSpace ℝ (Fin (n + 1))

                                                                                       
                                                                                           
                                                               

                                                             
                                                                                          
              
                                                         
                                                                              
                                                                                       
                   
                                                                                       

                                                                                               
                                                                                               
                                                                                   
                                        

                                                                                              
                                               
                                                                                                
                                                               

theorem recovered_0
    (i : Fin ((n + 1) / 2)) :
    2 * i.1 < n := by
  first
  | exact _root_.one_dimensional_total_variation_split_even_edge_lt
  | exact _root_.one_dimensional_total_variation_split_even_edge_lt (i := i)
  | solve | apply _root_.one_dimensional_total_variation_split_even_edge_lt <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_even_edge_lt <;> assumption

#print axioms recovered_0

def recovered_1
    (i : Fin ((n + 1) / 2)) : Fin n :=
  ⟨2 * i.1, one_dimensional_total_variation_split_even_edge_lt i⟩

                                                                                         

example : @recovered_1 = (by first | exact @_root_.one_dimensional_total_variation_split_even_edge | (apply _root_.one_dimensional_total_variation_split_even_edge <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_split_even_edge <;> assumption)) := rfl
#print axioms recovered_1
abbrev one_dimensional_total_variation_split_even_edge := @recovered_1

@[simp] theorem recovered_2
    (i : Fin ((n + 1) / 2)) :
    (one_dimensional_total_variation_split_even_edge i).1 = 2 * i.1 := by
  first
  | exact _root_.one_dimensional_total_variation_split_even_edge_val
  | exact _root_.one_dimensional_total_variation_split_even_edge_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_split_even_edge_val <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_even_edge_val <;> assumption

#print axioms recovered_2

theorem recovered_3
    (i : Fin (n / 2)) :
    2 * i.1 + 1 < n := by
  first
  | exact _root_.one_dimensional_total_variation_split_odd_edge_lt
  | exact _root_.one_dimensional_total_variation_split_odd_edge_lt (i := i)
  | solve | apply _root_.one_dimensional_total_variation_split_odd_edge_lt <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_odd_edge_lt <;> assumption

#print axioms recovered_3

def recovered_4
    (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.1 + 1, one_dimensional_total_variation_split_odd_edge_lt i⟩

                                                                                            

example : @recovered_4 = (by first | exact @_root_.one_dimensional_total_variation_split_odd_edge | (apply _root_.one_dimensional_total_variation_split_odd_edge <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_split_odd_edge <;> assumption)) := rfl
#print axioms recovered_4
abbrev one_dimensional_total_variation_split_odd_edge := @recovered_4

@[simp] theorem recovered_5
    (i : Fin (n / 2)) :
    (one_dimensional_total_variation_split_odd_edge i).1 = 2 * i.1 + 1 := by
  first
  | exact _root_.one_dimensional_total_variation_split_odd_edge_val
  | exact _root_.one_dimensional_total_variation_split_odd_edge_val (i := i)
  | solve | apply _root_.one_dimensional_total_variation_split_odd_edge_val <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_odd_edge_val <;> assumption

#print axioms recovered_5

def recovered_6
    (lam : PosReal) : En → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin ((n + 1) / 2),
          |D[n + 1] x (one_dimensional_total_variation_split_even_edge i)| : ℝ) : EReal)

                                                                                               
                                                                                                  
                                 

example : @recovered_6 = (by first | exact @_root_.one_dimensional_total_variation_split_even_edge_penalty | (apply _root_.one_dimensional_total_variation_split_even_edge_penalty <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_split_even_edge_penalty <;> assumption)) := rfl
#print axioms recovered_6
abbrev one_dimensional_total_variation_split_even_edge_penalty := @recovered_6

@[simp] theorem recovered_7
    (lam : PosReal) (x : En) :
    one_dimensional_total_variation_split_even_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin ((n + 1) / 2),
            |D[n + 1] x (one_dimensional_total_variation_split_even_edge i)| : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_split_even_edge_penalty_apply
  | exact _root_.one_dimensional_total_variation_split_even_edge_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_split_even_edge_penalty_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_even_edge_penalty_apply <;> assumption

#print axioms recovered_7

def recovered_8
    (lam : PosReal) : En → EReal :=
  fun x ↦
    (((lam : ℝ) *
        ∑ i : Fin (n / 2),
          |D[n + 1] x (one_dimensional_total_variation_split_odd_edge i)| : ℝ) : EReal)

                                                                                              
                                                                                                 
                                

example : @recovered_8 = (by first | exact @_root_.one_dimensional_total_variation_split_odd_edge_penalty | (apply _root_.one_dimensional_total_variation_split_odd_edge_penalty <;> assumption) | (intros; apply _root_.one_dimensional_total_variation_split_odd_edge_penalty <;> assumption)) := rfl
#print axioms recovered_8
abbrev one_dimensional_total_variation_split_odd_edge_penalty := @recovered_8

@[simp] theorem recovered_9
    (lam : PosReal) (x : En) :
    one_dimensional_total_variation_split_odd_edge_penalty lam x =
      (((lam : ℝ) *
          ∑ i : Fin (n / 2),
            |D[n + 1] x (one_dimensional_total_variation_split_odd_edge i)| : ℝ) : EReal) := by
  first
  | exact _root_.one_dimensional_total_variation_split_odd_edge_penalty_apply
  | exact _root_.one_dimensional_total_variation_split_odd_edge_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_split_odd_edge_penalty_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_odd_edge_penalty_apply <;> assumption

#print axioms recovered_9
local notation "G[" lam "]" =>
  (![one_dimensional_total_variation_split_even_edge_penalty lam,
    one_dimensional_total_variation_split_odd_edge_penalty lam] :
      Fin 2 → En → EReal)

                                                                                                 
                                 

@[simp] theorem recovered_10
    (lam : PosReal) (x : En) :
    finite_sum_objective G[lam] x =
      one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  first
  | exact _root_.one_dimensional_total_variation_split_penalties_apply
  | exact _root_.one_dimensional_total_variation_split_penalties_apply (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_split_penalties_apply <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_split_penalties_apply <;> assumption

#print axioms recovered_10

private def recovered_11 :
    Fin ((n + 1) / 2) ⊕ Fin (n / 2) → Fin n :=
  Sum.elim
    (fun i ↦ one_dimensional_total_variation_split_even_edge i)
    (fun i ↦ one_dimensional_total_variation_split_odd_edge i)

                                                                                           

example : @recovered_11 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index") <;> assumption)) := rfl
#print axioms recovered_11
abbrev alternating_edge_index := @recovered_11

private theorem recovered_12 :
    Function.Bijective (@alternating_edge_index n) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index_bijective")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index_bijective") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20.0.alternating_edge_index_bijective") <;> assumption

#print axioms recovered_12

theorem recovered_13
    (x : En) :
    (∑ e : Fin n, |D[n + 1] x e|) =
      (∑ i : Fin ((n + 1) / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_even_edge i)|) +
      (∑ i : Fin (n / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_odd_edge i)|) := by
  first
  | exact _root_.adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum
  | exact _root_.adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum (x := x)
  | solve | apply _root_.adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum <;> assumption
  | solve | symm; apply _root_.adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum <;> assumption

#print axioms recovered_13

theorem recovered_14
    (x : En) :
    one_dimensional_total_variation x =
      (∑ i : Fin ((n + 1) / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_even_edge i)|) +
      (∑ i : Fin (n / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_odd_edge i)|) := by
  first
  | exact _root_.TotalVariation.eq_even_odd_edge_abs_sum
  | exact _root_.TotalVariation.eq_even_odd_edge_abs_sum (x := x)
  | solve | apply _root_.TotalVariation.eq_even_odd_edge_abs_sum <;> assumption
  | solve | symm; apply _root_.TotalVariation.eq_even_odd_edge_abs_sum <;> assumption

#print axioms recovered_14

theorem recovered_15
    (lam : PosReal) (x : En) :
    ↑((lam : ℝ) * one_dimensional_total_variation x) =
      one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  first
  | exact _root_.one_dimensional_total_variation_penalty_eq_split_penalties
  | exact _root_.one_dimensional_total_variation_penalty_eq_split_penalties (lam := lam) (x := x)
  | solve | apply _root_.one_dimensional_total_variation_penalty_eq_split_penalties <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_penalty_eq_split_penalties <;> assumption

#print axioms recovered_15

theorem recovered_16
    (d : En) (lam : PosReal) :
    one_dimensional_total_variation_denoising_objective d lam =
      composite_model_objective
        (denoising_data_fidelity d)
        (finite_sum_objective G[lam]) := by
  first
  | exact _root_.one_dimensional_total_variation_denoising_fits_dual_block_model
  | exact _root_.one_dimensional_total_variation_denoising_fits_dual_block_model (d := d) (lam := lam)
  | solve | apply _root_.one_dimensional_total_variation_denoising_fits_dual_block_model <;> assumption
  | solve | symm; apply _root_.one_dimensional_total_variation_denoising_fits_dual_block_model <;> assumption

#print axioms recovered_16

theorem recovered_17
    (d x : En) (lam : PosReal) :
    one_dimensional_total_variation_denoising_objective d lam x =
      denoising_data_fidelity d x +
        one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  first
  | exact _root_.TotalVariation.denoising_objective_apply_eq_split_penalties
  | exact _root_.TotalVariation.denoising_objective_apply_eq_split_penalties (d := d) (x := x) (lam := lam)
  | solve | apply _root_.TotalVariation.denoising_objective_apply_eq_split_penalties <;> assumption
  | solve | symm; apply _root_.TotalVariation.denoising_objective_apply_eq_split_penalties <;> assumption

#print axioms recovered_17
end


end


end Recovery_F_0bb3fe669e75d7eaf79b7e56
