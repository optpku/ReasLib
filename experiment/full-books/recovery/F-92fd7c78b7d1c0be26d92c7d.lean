import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_8
import ReasLib.Analysis.Optimization.NonnegativeAffineFeasibility
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_92fd7c78b7d1c0be26d92c7d



                                                                               

noncomputable section

open Matrix
open scoped Matrix

section

variable {m n : ℕ}

                                                                                                
                                                                                                 
                                                                                                
                                                                                          
                                                                                             
                                                                                          

                                                                                                 
                                                                    
                                                                                         

theorem recovered_0 (x : Fin n → ℝ) :
    x⁺ ∈ Set.Ici (0 : Fin n → ℝ) := by
  -- Membership in the orthant is exactly pointwise nonnegativity.
  simpa [Set.mem_Ici] using posPart_nonneg x

/-  Algorithm 8.8: given a real matrix `A` with `A Aᵀ` invertible, a right-hand side `b`, and an
initial point `x0 ∈ ℝ^n_+`, Algorithm 1 generates the sequence
`x^{k+1} = [x^k - Aᵀ (A Aᵀ)⁻¹ (A x^k - b)]_+`, where `[·]_+` is the coordinatewise positive part.
-/

#print axioms recovered_0
alias «posPart_mem_nonnegative_orthant» := recovered_0

def recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
    (x0 : Set.Ici (0 : Fin n → ℝ)) : ℕ → Set.Ici (0 : Fin n → ℝ)
  | 0 => x0
  | k + 1 =>
      let xk := nonnegative_affine_feasibility_method A b x0 k
      ⟨((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⁺,
        posPart_mem_nonnegative_orthant
          ((xk : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (xk : Fin n → ℝ) - b)))⟩


example : @recovered_1 = (by first | exact @_root_.nonnegative_affine_feasibility_method | (apply _root_.nonnegative_affine_feasibility_method <;> assumption) | (intros; apply _root_.nonnegative_affine_feasibility_method <;> assumption)) := by
  funext m n A instInv b x0 k
  cases k <;> rfl
#print axioms recovered_1
noncomputable abbrev nonnegative_affine_feasibility_method := @_root_.nonnegative_affine_feasibility_method
section

variable (A : Matrix (Fin m) (Fin n) ℝ) [Invertible (A * A.transpose)] (b : Fin m → ℝ)
variable (x0 : Set.Ici (0 : Fin n → ℝ))

local notation "x[" k "]" => nonnegative_affine_feasibility_method A b x0 k

                                                                                              
       
                                                                                          

theorem recovered_2 :
    x[0] = x0 := by
  first
  | exact _root_.nonnegative_affine_feasibility_method_zero
  | solve | apply _root_.nonnegative_affine_feasibility_method_zero <;> assumption
  | solve | symm; apply _root_.nonnegative_affine_feasibility_method_zero <;> assumption

#print axioms recovered_2
alias «nonnegative_affine_feasibility_method_zero» := recovered_2

theorem recovered_3 (k : ℕ) :
    (x[k + 1] : Fin n → ℝ) =
      ((x[k] : Fin n → ℝ) - Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (x[k] : Fin n → ℝ) - b)))⁺ := by
  first
  | exact _root_.nonnegative_affine_feasibility_method_succ
  | exact _root_.nonnegative_affine_feasibility_method_succ (k := k)
  | solve | apply _root_.nonnegative_affine_feasibility_method_succ <;> assumption
  | solve | symm; apply _root_.nonnegative_affine_feasibility_method_succ <;> assumption

#print axioms recovered_3
alias «nonnegative_affine_feasibility_method_succ» := recovered_3
end

end


end


end Recovery_F_92fd7c78b7d1c0be26d92c7d
