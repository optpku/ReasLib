import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5f703ff990adf363e9d69a5f





                                                                               

noncomputable section

open scoped SoftThreshold

section

variable (n : ℕ)

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Em" => EuclideanSpace ℝ (Fin (n - 1))

                                                                                          
          

                                                             
                                                                                               
                         
                                                                                          
                                                                                               
                          
                                                                                       
                                                          

                         
                                                                                       
                                            
                                                                                               
                                                                                         
                               

                                                                                         

def recovered_0
    (d : En) (y : Em) :
    En :=
  Dᵀ[n] y + d

                                                                                      

example : @recovered_0 = @_root_.one_dimensional_total_variation_dpg_primal_point := rfl
#print axioms recovered_0
abbrev one_dimensional_total_variation_dpg_primal_point := @recovered_0

@[simp] theorem recovered_1
    (d : En) (y : Em) :
    one_dimensional_total_variation_dpg_primal_point n d y =
      Dᵀ[n] y + d := by
  first
  | exact _root_.one_dimensional_total_variation_dpg_primal_point_eq
  | exact _root_.one_dimensional_total_variation_dpg_primal_point_eq (d := d) (y := y)
  | solve | apply _root_.one_dimensional_total_variation_dpg_primal_point_eq <;> assumption

#print axioms recovered_1

def recovered_2
    (lam : PosReal) (x : En) (y : Em) :
    Em :=
  y - (1 / 4 : ℝ) • D[n] x +
    (1 / 4 : ℝ) •
      T_[4 * (lam : ℝ)] (D[n] x - (4 : ℝ) • y)

                                                                  
                                                  

example : @recovered_2 = @_root_.one_dimensional_total_variation_dpg_dual_update := rfl
#print axioms recovered_2
abbrev one_dimensional_total_variation_dpg_dual_update := @recovered_2

@[simp] theorem recovered_3
    (lam : PosReal) (x : En) (y : Em) :
    one_dimensional_total_variation_dpg_dual_update n lam x y =
      y - (1 / 4 : ℝ) • D[n] x +
        (1 / 4 : ℝ) •
          T_[4 * (lam : ℝ)] (D[n] x - (4 : ℝ) • y) := by
  first
  | exact _root_.one_dimensional_total_variation_dpg_dual_update_eq
  | exact _root_.one_dimensional_total_variation_dpg_dual_update_eq (lam := lam) (x := x) (y := y)
  | solve | apply _root_.one_dimensional_total_variation_dpg_dual_update_eq <;> assumption

#print axioms recovered_3
end

section

variable (n : ℕ) (d : EuclideanSpace ℝ (Fin n)) (lam : PosReal)
variable (y0 : EuclideanSpace ℝ (Fin (n - 1)))

                                                                              
                                                                                       
                                                                                        
                                                     
                      
                                                                    

def recovered_4 :
    ℕ → EuclideanSpace ℝ (Fin (n - 1))
  | 0 => y0
  | k + 1 =>
      let yk := _root_.one_dimensional_total_variation_dpg n d lam y0 k
      let xk := one_dimensional_total_variation_dpg_primal_point n d yk
      one_dimensional_total_variation_dpg_dual_update n lam xk yk

                                                                                 

example : @recovered_4 = @_root_.one_dimensional_total_variation_dpg := by
  funext n d lam y0 k
  cases k <;> rfl
#print axioms recovered_4
abbrev one_dimensional_total_variation_dpg := @_root_.one_dimensional_total_variation_dpg

def recovered_5 :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦
    one_dimensional_total_variation_dpg_primal_point n d
      (one_dimensional_total_variation_dpg n d lam y0 k)


example : @recovered_5 = @_root_.one_dimensional_total_variation_dpg_x := rfl
#print axioms recovered_5
abbrev one_dimensional_total_variation_dpg_x := @recovered_5
section

local notation "y[" k "]" => one_dimensional_total_variation_dpg n d lam y0 k
local notation "x[" k "]" => one_dimensional_total_variation_dpg_x n d lam y0 k

                                                                                 

@[simp] theorem recovered_6 :
    y[0] = y0 := by
  first
  | exact _root_.one_dimensional_total_variation_dpg_zero
  | solve | apply _root_.one_dimensional_total_variation_dpg_zero <;> assumption

#print axioms recovered_6

theorem recovered_7 (k : ℕ) :
    x[k] = Dᵀ[n] (y[k]) + d := by
  first
  | exact _root_.one_dimensional_total_variation_dpg_x_eq
  | exact _root_.one_dimensional_total_variation_dpg_x_eq (k := k)
  | solve | apply _root_.one_dimensional_total_variation_dpg_x_eq <;> assumption

#print axioms recovered_7

theorem recovered_8 (k : ℕ) :
    y[k + 1] = one_dimensional_total_variation_dpg_dual_update n lam x[k] y[k] := by
  first
  | exact _root_.one_dimensional_total_variation_dpg_succ
  | exact _root_.one_dimensional_total_variation_dpg_succ (k := k)
  | solve | apply _root_.one_dimensional_total_variation_dpg_succ <;> assumption

#print axioms recovered_8
end

end


end


end Recovery_F_5f703ff990adf363e9d69a5f
