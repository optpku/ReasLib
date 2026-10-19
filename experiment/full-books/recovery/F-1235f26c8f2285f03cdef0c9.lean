import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Algorithm_13_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1235f26c8f2285f03cdef0c9




                                                                               

open scoped BigOperators

noncomputable section

section

variable {n l : ℕ}

local notation "E" => Fin n → ℝ

                                                                                            
                                                                                           
                                                                

                                                                        
                                                                                                
                                                                     
                                                        
                                                                                             
                                           
                                                                                                 

                                                                                               
                                                                                              
                                                                                                 
                                                                                             
                                                                                              
                                 

                                                                                                 
                                                                                          
                                                                  
                                                               

variable {f_q : E → ℝ} {a : Fin l → E} {p : Fin l} {xTilde0 x0 : E}
variable {vTilde0 v0 : stdSimplex ℝ (Fin l)}

                                                                                                 
                                                                                                
                                                                                               
                                                                                                  
                                                                      
                                                                       
                                        

variable {Q : positiveDefiniteMatrices n} {b : E} {a : Fin l → E}
variable {p : Fin l} {xTilde0 x0 : E} {vTilde0 v0 : stdSimplex ℝ (Fin l)}

namespace algorithm_13_6_initialization

set_option linter.unusedVariables false in
                                                                                              
                                                                                                  
                                              

theorem recovered_2 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    (h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0) :
    IsStrictVertexSublevelInitialPoint (polytope_quadratic_objective Q b) a x0 v0 := by
  first
  | exact _root_.algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint
  | exact _root_.algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint (n := n) (l := l) (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) (h := h)
  | solve | apply _root_.algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint <;> assumption

#print axioms algorithm_13_6_initialization.recovered_2
abbrev toIsStrictVertexSublevelInitialPoint := @algorithm_13_6_initialization.recovered_2

def recovered_3 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    [algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0] :
    IsStrictVertexSublevelInitialPoint (polytope_quadratic_objective Q b) a x0 v0 :=
                                                                
  toIsStrictVertexSublevelInitialPoint
    (Q := Q) (b := b) (a := a) (p := p)
    (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0)
    (inferInstance)


#print axioms algorithm_13_6_initialization.recovered_3
example {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)} [h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0] :
    recovered_3 (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) =
      _root_.algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint h := rfl
set_option linter.unusedVariables false in
                                                                                                 

theorem recovered_4 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    (h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0) (i : Fin l) :
    polytope_quadratic_objective Q b x0 < polytope_quadratic_objective Q b (a i) := by
  first
  | exact _root_.algorithm_13_6_initialization.objective_lt_vertex
  | exact _root_.algorithm_13_6_initialization.objective_lt_vertex (n := n) (l := l) (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) (h := h) (i := i)
  | solve | apply _root_.algorithm_13_6_initialization.objective_lt_vertex <;> assumption

#print axioms algorithm_13_6_initialization.recovered_4
abbrev objective_lt_vertex := @algorithm_13_6_initialization.recovered_4
set_option linter.unusedVariables false in
                                                                                                  
  

theorem recovered_5 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    (h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0) :
    x0 = ∑ i, v0 i • a i := by
  first
  | exact _root_.algorithm_13_6_initialization.eq_weighted_sum
  | exact _root_.algorithm_13_6_initialization.eq_weighted_sum (n := n) (l := l) (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) (h := h)
  | solve | apply _root_.algorithm_13_6_initialization.eq_weighted_sum <;> assumption

#print axioms algorithm_13_6_initialization.recovered_5
abbrev eq_weighted_sum := @algorithm_13_6_initialization.recovered_5
set_option linter.unusedVariables false in
                                                                              

theorem recovered_6 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    (h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0) (i : Fin l) :
    0 < v0 i := by
  first
  | exact _root_.algorithm_13_6_initialization.weight_pos
  | exact _root_.algorithm_13_6_initialization.weight_pos (n := n) (l := l) (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) (h := h) (i := i)
  | solve | apply _root_.algorithm_13_6_initialization.weight_pos <;> assumption

#print axioms algorithm_13_6_initialization.recovered_6
abbrev weight_pos := @algorithm_13_6_initialization.recovered_6
set_option linter.unusedVariables false in
                                                                        
                          

theorem recovered_7 {n l : ℕ} {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → (Fin n → ℝ)} {p : Fin l} {xTilde0 x0 : Fin n → ℝ} {vTilde0 v0 : stdSimplex ℝ (Fin l)}
    (h : algorithm_13_6_initialization Q b a p xTilde0 x0 vTilde0 v0) :
    x0 ∈ polytope_quadratic_feasible_set a := by
  first
  | exact _root_.algorithm_13_6_initialization.mem_feasible_set
  | exact _root_.algorithm_13_6_initialization.mem_feasible_set (n := n) (l := l) (Q := Q) (b := b) (a := a) (p := p) (xTilde0 := xTilde0) (x0 := x0) (vTilde0 := vTilde0) (v0 := v0) (h := h)
  | solve | apply _root_.algorithm_13_6_initialization.mem_feasible_set <;> assumption

#print axioms algorithm_13_6_initialization.recovered_7
abbrev mem_feasible_set := @algorithm_13_6_initialization.recovered_7
end algorithm_13_6_initialization

end


end


end Recovery_F_1235f26c8f2285f03cdef0c9
