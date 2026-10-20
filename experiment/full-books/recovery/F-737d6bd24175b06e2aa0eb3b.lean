import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_9
import ReasLib.Analysis.Optimization.GreedyLinearFeasibility
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_737d6bd24175b06e2aa0eb3b



                                                                               

noncomputable section

section

variable {m n : ℕ}

local notation "E" => Fin n → ℝ

                                                                                              
                                                                                                
                                                                                                 
                                                                                      
                                                                                         
                                             

                                                                              

def recovered_0
    (a : Fin m → E) (b : Fin m → ℝ) (x : E) (j : Fin m) : ℝ :=
  |dotProduct (a j) x - b j| / ‖a j‖

                                                                                               
                                                 
                                                                                
                            

example : @recovered_0 = (by first | exact @_root_.GreedyLinearFeasibility.normalizedRowResidual | (apply _root_.GreedyLinearFeasibility.normalizedRowResidual <;> assumption) | (intros; apply _root_.GreedyLinearFeasibility.normalizedRowResidual <;> assumption)) := rfl
#print axioms recovered_0
abbrev normalized_row_residual
    (a : Fin m → E) (b : Fin m → ℝ) (x : E) (j : Fin m) : ℝ :=
  |dotProduct (a j) x - b j| / ‖a j‖

                                                                                               
                                                 
                                                                                
                            

@[simp] theorem recovered_1
    (a : Fin m → E) (b : Fin m → ℝ) (x : E) (j : Fin m) :
    normalized_row_residual a b x j = |dotProduct (a j) x - b j| / ‖a j‖ := by
  -- Unfolding the residual definition exposes the normalized affine-row violation verbatim.
  rfl

/-  Algorithm 8.9: given affine rows `a_iᵀ x = b_i`, an initial point `x0`, and a rule choosing
at each iterate a row with maximal normalized residual, the greedy linear-feasibility projection
method updates `x^k` either by the orthogonal correction onto the selected row hyperplane or by
the positive part `x⁺ = [x]_+`, according to which correction is farther from the current
iterate. -/

#print axioms recovered_1
alias «normalized_row_residual_eq» := recovered_1

def recovered_2
    (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := recovered_2 a b i x0 k
      let ik := i k xk
      if normalized_row_residual a b xk ik > ‖xk - xk⁺‖ then
        xk - ((dotProduct (a ik) xk - b ik) / ‖a ik‖ ^ (2 : ℕ)) • a ik
      else
        xk⁺

                                                                                                
                                                                                              
                                          

theorem recovered_owner_equation_2 (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : recovered_2 (a := a) (b := b) (i := i) (x0 := x0) = (_root_.GreedyLinearFeasibility.iterate a b i x0) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [recovered_2, GreedyLinearFeasibility.iterate, ih]
      rfl
#print axioms recovered_owner_equation_2
#print axioms recovered_2
noncomputable abbrev greedy_linear_feasibility_projection_method := @_root_.GreedyLinearFeasibility.iterate

def recovered_3
    (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : Prop :=
  ∀ k,
    let xk := greedy_linear_feasibility_projection_method a b i x0 k
    ∀ j : Fin m,
      normalized_row_residual a b xk j ≤ normalized_row_residual a b xk (i k xk)


example : @recovered_3 = (by first | exact @_root_.GreedyLinearFeasibility.IsAdmissible | (apply _root_.GreedyLinearFeasibility.IsAdmissible <;> assumption) | (intros; apply _root_.GreedyLinearFeasibility.IsAdmissible <;> assumption)) := rfl
#print axioms recovered_3
abbrev greedy_linear_feasibility_projection_method_is_admissible
    (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : Prop :=
  ∀ k,
    let xk := greedy_linear_feasibility_projection_method a b i x0 k
    ∀ j : Fin m,
      normalized_row_residual a b xk j ≤ normalized_row_residual a b xk (i k xk)

section

variable (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
  (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ)

local notation "x[" k "]" => greedy_linear_feasibility_projection_method a b i x0 k

                                                   
                                                        
                                                                                                

theorem recovered_4 :
    x[0] = x0 := by
  -- The initialization step is exactly the `0` branch of the recursive definition.
  rfl

-- Proof sketch: unfold the recursive definition of
-- `greedy_linear_feasibility_projection_method` at `k + 1`.
/-  One step of the greedy linear-feasibility projection method chooses between the affine
row-correction update along the selected row and the coordinatewise positive part of the current
iterate. -/

#print axioms recovered_4
alias «greedy_linear_feasibility_projection_method_zero» := recovered_4

theorem recovered_5 (k : ℕ) :
    x[k + 1] =
      if normalized_row_residual a b x[k] (i k x[k]) > ‖x[k] - x[k]⁺‖ then
        x[k] -
          ((dotProduct (a (i k x[k])) x[k] - b (i k x[k])) /
              ‖a (i k x[k])‖ ^ (2 : ℕ)) •
            a (i k x[k])
      else
        x[k]⁺ := by
  -- Unfolding one recursive step reveals the row-correction/positive-part update verbatim.
  rfl

-- Proof sketch: unfold `greedy_linear_feasibility_projection_method_is_admissible`, specialize
-- at the index `k`, and evaluate the resulting maximality condition at the competitor row `j`.
/-  Under the admissibility condition, the selected row at iteration `k` has normalized residual
at least as large as every other row. -/

#print axioms recovered_5
alias «greedy_linear_feasibility_projection_method_succ» := recovered_5

theorem recovered_6
    (h : greedy_linear_feasibility_projection_method_is_admissible a b i x0) (k : ℕ)
    (j : Fin m) :
    normalized_row_residual a b x[k] j ≤ normalized_row_residual a b x[k] (i k x[k]) := by
  -- The admissibility predicate stores exactly the maximal normalized-residual inequality.
  simpa [greedy_linear_feasibility_projection_method_is_admissible] using h k j


#print axioms recovered_6
alias «greedy_linear_feasibility_projection_method_selected_row_maximizes» := recovered_6
end

end


end


end Recovery_F_737d6bd24175b06e2aa0eb3b
