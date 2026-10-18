import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9607af8fec6a59d4f9bdcc61

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

open scoped BigOperators
open WithLp (toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

local notation "Δ" => stdSimplex ℝ ι
local notation "E" => EuclideanSpace ℝ ι

                                                                                              
                                                 

                                                                                    
                                                                       
                                                                                             
                       
                                                                                         
                                    
                                                                              
                                                                
                                                                                      
                                                                                               
                                                             

               
                                                         
                                                                                      
                                             
                                                                                   

                                                                                                  
                                                                                                  
                                                                                         

                                                                                                  
                                                                            

private def recovered_0 (x : E) : ι → ℝ :=
  if x = 0 then
    fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  else
    fun j ↦ |x j| / ‖x‖₁

                                                                               

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer") := rfl
#print axioms recovered_0
abbrev l1SquareVariationalOptimizer := @recovered_0

private lemma recovered_1 (x : E) (hx : x ≠ 0) : 0 < ‖x‖₁ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1_norm_pos_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1_norm_pos_of_ne_zero") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1_norm_pos_of_ne_zero") <;> assumption

#print axioms recovered_1
abbrev l1_norm_pos_of_ne_zero := @recovered_1

private lemma recovered_2 (s : Finset ι) (f : ι → ℝ) :
    Finset.sum s (fun i ↦ ((f i : ℝ) : EReal)) = ((Finset.sum s f : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.ereal_coe_finset_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.ereal_coe_finset_sum") (s := s) (f := f)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.ereal_coe_finset_sum") <;> assumption

#print axioms recovered_2
abbrev ereal_coe_finset_sum := @recovered_2

private lemma recovered_3 {x n : ℝ} (hn : n ≠ 0) :
    x ^ (2 : ℕ) / (|x| / n) = |x| * n := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_div_abs_div_eq_abs_mul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_div_abs_div_eq_abs_mul") (x := x) (n := n) (hn := hn)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_div_abs_div_eq_abs_mul") <;> assumption

#print axioms recovered_3
abbrev sq_div_abs_div_eq_abs_mul := @recovered_3

private lemma recovered_4 (s t : ℝ) : φ (s, t) ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.quadratic_over_linear_ne_bot")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.quadratic_over_linear_ne_bot") (s := s) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.quadratic_over_linear_ne_bot") <;> assumption

#print axioms recovered_4
abbrev quadratic_over_linear_ne_bot := @recovered_4

private lemma recovered_5 (x : E) :
    l1SquareVariationalOptimizer x ∈ Δ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_mem_stdSimplex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_mem_stdSimplex") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_mem_stdSimplex") <;> assumption

#print axioms recovered_5
abbrev l1SquareVariationalOptimizer_mem_stdSimplex := @recovered_5

private lemma recovered_6
    (x : E) (lam : ι → ℝ) (hΔ : lam ∈ Δ) :
    ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) ≤ ∑ j, φ (x j, lam j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex") (x := x) (lam := lam) (hΔ := hΔ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex") <;> assumption

#print axioms recovered_6
abbrev sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex := @recovered_6

private lemma recovered_7 (x : E) :
    ∑ j, φ (x j, l1SquareVariationalOptimizer x j) =
      ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer") <;> assumption

#print axioms recovered_7
abbrev sum_quadratic_over_linear_at_l1SquareVariationalOptimizer := @recovered_7

private theorem recovered_8 (x : E) :
    IsMinOn
      (fun lam : ι → ℝ ↦ separableSum (fun j : ι ↦ fun t ↦ φ (x j, t)) (toLp 2 lam)) Δ
      (l1SquareVariationalOptimizer x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_isMinOn")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_isMinOn") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69.0.l1SquareVariationalOptimizer_isMinOn") <;> assumption

#print axioms recovered_8
abbrev l1SquareVariationalOptimizer_isMinOn := @recovered_8

theorem recovered_9 (x : E) :
    sInf ((fun lam : ι → ℝ ↦ ∑ j, φ (x j, lam j)) '' Δ) =
      ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm
  | exact _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm (x := x)
  | solve | apply _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm <;> assumption

#print axioms recovered_9
abbrev l1SquareVariationalObjective_sInf_eq_sq_l1_norm := @recovered_9
end


end


end Recovery_F_9607af8fec6a59d4f9bdcc61
