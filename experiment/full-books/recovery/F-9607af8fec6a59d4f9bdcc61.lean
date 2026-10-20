import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_69
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_11
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import ReasLib.Analysis.Convex.QuadraticOverLinear
import ReasLib.Analysis.Convex.QuadraticOverLinearSimplex
import ReasLib.Analysis.Real.ExtendedSupInf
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

                                                                               

example : @recovered_0 = (by first | exact @_root_.l1SquareVariationalOptimizer | (apply _root_.l1SquareVariationalOptimizer <;> assumption) | (intros; apply _root_.l1SquareVariationalOptimizer <;> assumption)) := rfl
#print axioms recovered_0
private abbrev l1SquareVariationalOptimizer (x : E) : ι → ℝ :=
  if x = 0 then
    fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  else
    fun j ↦ |x j| / ‖x‖₁

                                                                               

private lemma recovered_1 (x : E) (hx : x ≠ 0) : 0 < ‖x‖₁ := by
                                                                                                  
  by_contra hnonpos
  have hnorm_nonneg : 0 ≤ ‖x‖₁ := by
    rw [EuclideanSpace.l1Norm_eq_sum_abs]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hnorm_eq : ‖x‖₁ = 0 := by
    linarith
  have hzero_abs :
      (fun i ↦ |x i|) = 0 :=
    (Fintype.sum_eq_zero_iff_of_nonneg
      (f := fun i ↦ |x i|)
      (show 0 ≤ fun i ↦ |x i| from fun i ↦ abs_nonneg _)).1 <| by
        simpa [EuclideanSpace.l1Norm_eq_sum_abs] using hnorm_eq
  have hx0 : x = 0 := by
                                                                                 
    ext i
    have hi : |x i| = 0 := by
      simpa using congrFun hzero_abs i
    simpa [abs_eq_zero] using hi
  exact hx hx0
#print axioms recovered_1
alias «l1_norm_pos_of_ne_zero» := recovered_1

private lemma recovered_2 (s : Finset ι) (f : ι → ℝ) :
    Finset.sum s (fun i ↦ ((f i : ℝ) : EReal)) = ((Finset.sum s f : ℝ) : EReal) := by
  first
  | exact _root_.ereal_coe_finset_sum
  | exact _root_.ereal_coe_finset_sum (s := s) (f := f)
  | solve | apply _root_.ereal_coe_finset_sum <;> assumption
  | solve | symm; apply _root_.ereal_coe_finset_sum <;> assumption

#print axioms recovered_2
alias «ereal_coe_finset_sum» := recovered_2

private lemma recovered_3 {x n : ℝ} (hn : n ≠ 0) :
    x ^ (2 : ℕ) / (|x| / n) = |x| * n := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.QuadraticOverLinearSimplex.0.sq_div_abs_div_eq_abs_mul")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.QuadraticOverLinearSimplex.0.sq_div_abs_div_eq_abs_mul") (x := x) (n := n) (hn := hn)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.QuadraticOverLinearSimplex.0.sq_div_abs_div_eq_abs_mul") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.QuadraticOverLinearSimplex.0.sq_div_abs_div_eq_abs_mul") <;> assumption

#print axioms recovered_3
alias «sq_div_abs_div_eq_abs_mul» := recovered_3

private lemma recovered_4 (s t : ℝ) : φ (s, t) ≠ ⊥ := by
  first
  | exact _root_.quadratic_over_linear_ne_bot
  | exact _root_.quadratic_over_linear_ne_bot (s := s) (t := t)
  | solve | apply _root_.quadratic_over_linear_ne_bot <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_ne_bot <;> assumption

#print axioms recovered_4
alias «quadratic_over_linear_ne_bot» := recovered_4

private lemma recovered_5 (x : E) :
    l1SquareVariationalOptimizer x ∈ Δ := by
  first
  | exact _root_.l1SquareVariationalOptimizer_mem_stdSimplex
  | exact _root_.l1SquareVariationalOptimizer_mem_stdSimplex (x := x)
  | solve | apply _root_.l1SquareVariationalOptimizer_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.l1SquareVariationalOptimizer_mem_stdSimplex <;> assumption

#print axioms recovered_5
alias «l1SquareVariationalOptimizer_mem_stdSimplex» := recovered_5

private lemma recovered_6
    (x : E) (lam : ι → ℝ) (hΔ : lam ∈ Δ) :
    ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) ≤ ∑ j, φ (x j, lam j) := by
  first
  | exact _root_.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex
  | exact _root_.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex (x := x) (lam := lam) (hΔ := hΔ)
  | solve | apply _root_.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex <;> assumption

#print axioms recovered_6
alias «sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex» := recovered_6

private lemma recovered_7 (x : E) :
    ∑ j, φ (x j, l1SquareVariationalOptimizer x j) =
      ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer
  | exact _root_.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer (x := x)
  | solve | apply _root_.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer <;> assumption
  | solve | symm; apply _root_.sum_quadratic_over_linear_at_l1SquareVariationalOptimizer <;> assumption

#print axioms recovered_7
alias «sum_quadratic_over_linear_at_l1SquareVariationalOptimizer» := recovered_7

private theorem recovered_8 (x : E) :
    IsMinOn
      (fun lam : ι → ℝ ↦ separableSum (fun j : ι ↦ fun t ↦ φ (x j, t)) (toLp 2 lam)) Δ
      (l1SquareVariationalOptimizer x) := by
  first
  | exact _root_.l1SquareVariationalOptimizer_isMinOn
  | exact _root_.l1SquareVariationalOptimizer_isMinOn (x := x)
  | solve | apply _root_.l1SquareVariationalOptimizer_isMinOn <;> assumption
  | solve | symm; apply _root_.l1SquareVariationalOptimizer_isMinOn <;> assumption

#print axioms recovered_8
alias «l1SquareVariationalOptimizer_isMinOn» := recovered_8

theorem recovered_9 (x : E) :
    sInf ((fun lam : ι → ℝ ↦ ∑ j, φ (x j, lam j)) '' Δ) =
      ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm
  | exact _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm (x := x)
  | solve | apply _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm <;> assumption
  | solve | symm; apply _root_.l1SquareVariationalObjective_sInf_eq_sq_l1_norm <;> assumption

#print axioms recovered_9
alias «l1SquareVariationalObjective_sInf_eq_sq_l1_norm» := recovered_9
end


end


end Recovery_F_9607af8fec6a59d4f9bdcc61
