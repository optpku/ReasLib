import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_18
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_14
import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
import ReasLib.Analysis.Convex.StdSimplexL1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_082ad0fa6438c0179607afa0



                                                                               

noncomputable section

open WithLp (ofLp)

section

variable {n : ℕ}

local notation "Δ" => stdSimplex ℝ (Fin n)
local notation "E₁" => WithLp 1 (Fin n → ℝ)
local notation "Δ₁" => Set.preimage (ofLp : E₁ → Fin n → ℝ) Δ

                                                                                               
                                                                           
                                                                                                 
                                                                                                  
                                                                                             
                                                                  

                                                                                     
                                                                                           
                 
                                                                       
                                                                                          
         

@[simp] theorem recovered_0 {x : E₁} (hx : x ∈ Δ₁) :
    ‖x‖ = 1 := by
  first
  | exact _root_.l1_norm_eq_one_of_mem_stdSimplex
  | exact _root_.l1_norm_eq_one_of_mem_stdSimplex (x := x) (hx := hx)
  | solve | apply _root_.l1_norm_eq_one_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.l1_norm_eq_one_of_mem_stdSimplex <;> assumption

#print axioms recovered_0

@[simp] theorem recovered_1 {x : E₁} (hx : x ∈ Δ₁) :
    ‖x‖ ^ (2 : ℕ) = 1 := by
  first
  | exact _root_.l1_norm_sq_eq_one_of_mem_stdSimplex
  | exact _root_.l1_norm_sq_eq_one_of_mem_stdSimplex (x := x) (hx := hx)
  | solve | apply _root_.l1_norm_sq_eq_one_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.l1_norm_sq_eq_one_of_mem_stdSimplex <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (α : ℝ) {x : E₁} (hx : x ∈ Δ₁) :
    (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ) =
      (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α := by
  first
  | exact _root_.negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex
  | exact _root_.negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex (α := α) (x := x) (hx := hx)
  | solve | apply _root_.negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex <;> assumption

#print axioms recovered_2

theorem recovered_3 (α : ℝ) :
    Set.EqOn
      (fun x : E₁ ↦
        (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ))
      (fun x : E₁ ↦ (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α)
      Δ₁ := by
  first
  | exact _root_.negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex
  | exact _root_.negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex (α := α)
  | solve | apply _root_.negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex <;> assumption
  | solve | symm; apply _root_.negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex <;> assumption

#print axioms recovered_3

theorem recovered_4 (α : ℝ) :
    ConvexOn ℝ Δ₁
      (fun x : E₁ ↦
        (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex
  | exact _root_.negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex (α := α)
  | solve | apply _root_.negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex <;> assumption
  | solve | symm; apply _root_.negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex <;> assumption

#print axioms recovered_4

lemma recovered_5 (i : Fin n) :
    (negative_entropy_on_stdSimplex n (Pi.single i (1 : ℝ))).toReal = 0 := by
  first
  | exact _root_.entropyValue_singleVertex
  | exact _root_.entropyValue_singleVertex (i := i)
  | solve | apply _root_.entropyValue_singleVertex <;> assumption
  | solve | symm; apply _root_.entropyValue_singleVertex <;> assumption

#print axioms recovered_5

lemma recovered_6
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) (i : Fin n) :
    (((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : E₁) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : E₁)) i) =
      if i = i0 ∨ i = i1 then (1 / 2 : ℝ) else 0 := by
  first
  | exact _root_.twoVertexMidpoint_apply
  | exact _root_.twoVertexMidpoint_apply (i0 := i0) (i1 := i1) (h01 := h01) (i := i)
  | solve | apply _root_.twoVertexMidpoint_apply <;> assumption
  | solve | symm; apply _root_.twoVertexMidpoint_apply <;> assumption

#print axioms recovered_6

lemma recovered_7
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) (i : Fin n) :
    (((PiLp.single 1 i0 (1 : ℝ) : E₁) - (PiLp.single 1 i1 (1 : ℝ) : E₁)) i) =
      if i = i0 then 1 else if i = i1 then (-1 : ℝ) else 0 := by
  first
  | exact _root_.twoVertexDifference_apply
  | exact _root_.twoVertexDifference_apply (i0 := i0) (i1 := i1) (h01 := h01) (i := i)
  | solve | apply _root_.twoVertexDifference_apply <;> assumption
  | solve | symm; apply _root_.twoVertexDifference_apply <;> assumption

#print axioms recovered_7

lemma recovered_8
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) :
    (negative_entropy_on_stdSimplex n
      (ofLp ((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : E₁) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : E₁)))).toReal = - Real.log 2 := by
  first
  | exact _root_.entropyValue_twoVertexMidpoint
  | exact _root_.entropyValue_twoVertexMidpoint (i0 := i0) (i1 := i1) (h01 := h01)
  | solve | apply _root_.entropyValue_twoVertexMidpoint <;> assumption
  | solve | symm; apply _root_.entropyValue_twoVertexMidpoint <;> assumption

#print axioms recovered_8

lemma recovered_9
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) :
    ‖(PiLp.single 1 i0 (1 : ℝ) : E₁) - (PiLp.single 1 i1 (1 : ℝ) : E₁)‖ = 2 := by
  first
  | exact _root_.l1Norm_twoVertexDifference
  | exact _root_.l1Norm_twoVertexDifference (i0 := i0) (i1 := i1) (h01 := h01)
  | solve | apply _root_.l1Norm_twoVertexDifference <;> assumption
  | solve | symm; apply _root_.l1Norm_twoVertexDifference <;> assumption

#print axioms recovered_9

lemma recovered_10
    (hn : 1 < n) :
    ¬ StrongConvexOn Δ₁ 2
        (fun x : E₁ ↦
          (negative_entropy_on_stdSimplex n (ofLp x)).toReal - 2 * ‖x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.not_two_strongConvexOn_negative_entropy_sub_two_l1Square
  | exact _root_.not_two_strongConvexOn_negative_entropy_sub_two_l1Square (hn := hn)
  | solve | apply _root_.not_two_strongConvexOn_negative_entropy_sub_two_l1Square <;> assumption
  | solve | symm; apply _root_.not_two_strongConvexOn_negative_entropy_sub_two_l1Square <;> assumption

#print axioms recovered_10

theorem recovered_11
    (hn : 1 < n) :
    ¬ ∀ α > 0,
      StrongConvexOn Δ₁ α
        (fun x : E₁ ↦
          (negative_entropy_on_stdSimplex n (ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square
  | exact _root_.not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square (hn := hn)
  | solve | apply _root_.not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square <;> assumption
  | solve | symm; apply _root_.not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_082ad0fa6438c0179607afa0
