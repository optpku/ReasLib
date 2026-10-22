import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_65
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.MaxRowResidualCoordinate
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dc97dffc4aa7f6c7e6a4bfe8




                                                                               

noncomputable section

section

variable {n : ℕ}

local notation "E" => Fin n → ℝ

                                                                                         
                                                                                        
                                  

                                                                                          
                                                                                                  
                 
                                                                                       
                                                                                               
                                                                                      
                                                                                                  
                                 

                                                                                                  
                                                                     

                                                                                        
                                                                                         
                                                                                           
        
                                                                       

def recovered_0
    (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal)
    (i : ℕ → E → Fin n) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := recovered_0 A b Lf1 i x0 k
      let ik := i k xk
      xk + Pi.single ik (- (dotProduct (A ik) xk + b ik) / (Lf1 : ℝ))

                                                                                           
                                                                
                         

theorem recovered_owner_equation_0 (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → E → Fin n) (x0 : E) : recovered_0 (A := A) (b := b) (Lf1 := Lf1) (i := i) (x0 := x0) = (_root_.MaxRowResidualCoordinate.iterate A b Lf1 i x0) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simpa only [recovered_0, MaxRowResidualCoordinate.iterate, ih]
#print axioms recovered_owner_equation_0
#print axioms recovered_0
noncomputable abbrev max_row_residual_coordinate_method := @recovered_0

def recovered_1
    (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal)
    (i : ℕ → E → Fin n) (x0 : E) : Prop :=
  ∀ k,
    let xk := max_row_residual_coordinate_method A b Lf1 i x0 k
    ∀ j : Fin n, |dotProduct (A j) xk + b j| ≤ |dotProduct (A (i k xk)) xk + b (i k xk)|


theorem recovered_owner_equation_1 (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → E → Fin n) (x0 : E) : recovered_1 (A := A) (b := b) (Lf1 := Lf1) (i := i) (x0 := x0) = (_root_.MaxRowResidualCoordinate.IsAdmissible A b Lf1 i x0) := by
  simp only [recovered_1, max_row_residual_coordinate_method, recovered_owner_equation_0, MaxRowResidualCoordinate.IsAdmissible]
#print axioms recovered_owner_equation_1
#print axioms recovered_1
abbrev max_row_residual_coordinate_method_is_admissible
    (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal)
    (i : ℕ → E → Fin n) (x0 : E) : Prop :=
  ∀ k,
    let xk := max_row_residual_coordinate_method A b Lf1 i x0 k
    ∀ j : Fin n, |dotProduct (A j) xk + b j| ≤ |dotProduct (A (i k xk)) xk + b (i k xk)|

section

variable (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → E → Fin n) (x0 : E)

local notation "x[" k "]" => max_row_residual_coordinate_method A b Lf1 i x0 k

                                                                                                
                                                                                           

theorem recovered_2 {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ) :
    (max_row_residual_coordinate_method A b Lf1 i x0 (0)) = x0 := by
  exact rfl
#print axioms recovered_2
alias «max_row_residual_coordinate_method_zero» := recovered_2

theorem recovered_3 {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ) (k : ℕ) :
    (max_row_residual_coordinate_method A b Lf1 i x0 (k + 1)) =
      (max_row_residual_coordinate_method A b Lf1 i x0 (k)) + Pi.single (i k (max_row_residual_coordinate_method A b Lf1 i x0 (k)))
        (- (dotProduct (A (i k (max_row_residual_coordinate_method A b Lf1 i x0 (k)))) (max_row_residual_coordinate_method A b Lf1 i x0 (k)) + b (i k (max_row_residual_coordinate_method A b Lf1 i x0 (k)))) / (Lf1 : ℝ)) := by
  exact rfl
#print axioms recovered_3
alias «max_row_residual_coordinate_method_succ» := recovered_3
set_option linter.unusedVariables false in
                                                                                                
                                     

theorem recovered_4 {n : ℕ} (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ)
    (h : max_row_residual_coordinate_method_is_admissible A b Lf1 i x0) (k : ℕ) (j : Fin n) :
    |dotProduct (A j) (max_row_residual_coordinate_method A b Lf1 i x0 (k)) + b j| ≤ |dotProduct (A (i k (max_row_residual_coordinate_method A b Lf1 i x0 (k)))) (max_row_residual_coordinate_method A b Lf1 i x0 (k)) + b (i k (max_row_residual_coordinate_method A b Lf1 i x0 (k)))| := by
  exact h k j
#print axioms recovered_4
alias «max_row_residual_coordinate_method_selected_index_maximizes» := recovered_4
end

end


end


end Recovery_F_dc97dffc4aa7f6c7e6a4bfe8
