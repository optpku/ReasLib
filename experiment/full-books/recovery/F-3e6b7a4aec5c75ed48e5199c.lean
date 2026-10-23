import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_42
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import ReasLib.Analysis.Convex.EuclideanSubdifferential
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.InnerProductSpace.Quadratic
import ReasLib.Analysis.Optimization.Moreau
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3e6b7a4aec5c75ed48e5199c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

universe u

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

recall strongDualSubdifferential

                                                            

                
                                                                     
                                                                                         
                             
                                                                                 
                                                                                             
                                                                                                  
                        
                                                                                              
                                                                                          
                                                                                              
                  
                                                                                                  
                                                                                                
                                                                                                  
                            

             
                                                                          
                              
                                                                                             
                                                                                         
                                                                                         
                                                                                           
                             

section FirmlyNonexpansive

variable (f : E → EReal)

                                                                                                
                                                                                
                           
                                                                          
                                                                                  

theorem recovered_0
    (u v : E) {gᵤ gᵥ : StrongDual ℝ E}
    (hu : gᵤ ∈ strongDualSubdifferential f u)
    (hv : gᵥ ∈ strongDualSubdifferential f v)
    (hfu_bot : f u ≠ ⊥) (hfv_bot : f v ≠ ⊥) :
    0 ≤ (gᵤ - gᵥ) (u - v) := by
  first
  | exact _root_.strongDualSubdifferential_mono
  | exact _root_.strongDualSubdifferential_mono (u := u) (v := v) (gᵤ := gᵤ) (gᵥ := gᵥ) (hu := hu) (hv := hv) (hfu_bot := hfu_bot) (hfv_bot := hfv_bot)
  | solve | apply _root_.strongDualSubdifferential_mono <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_mono <;> assumption

#print axioms recovered_0

theorem recovered_1
    (x y u v : E)
    (hx : toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u)
    (hy : toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v)
    (hfu_bot : f u ≠ ⊥) (hfv_bot : f v ≠ ⊥) :
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ) := by
  first
  | exact _root_.toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive
  | exact _root_.toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive (x := x) (y := y) (u := u) (v := v) (hx := hx) (hy := hy) (hfu_bot := hfu_bot) (hfv_bot := hfv_bot)
  | solve | apply _root_.toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive <;> assumption
  | solve | symm; apply _root_.toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive <;> assumption

#print axioms recovered_1

theorem recovered_2
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ) := by
  first
  | exact _root_.prox_eq_singleton_firmly_nonexpansive
  | exact _root_.prox_eq_singleton_firmly_nonexpansive (x := x) (y := y) (u := u) (v := v) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hx := hx) (hy := hy)
  | solve | apply _root_.prox_eq_singleton_firmly_nonexpansive <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_firmly_nonexpansive <;> assumption

#print axioms recovered_2

theorem recovered_3
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    ‖u - v‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.prox_eq_singleton_nonexpansive
  | exact _root_.prox_eq_singleton_nonexpansive (x := x) (y := y) (u := u) (v := v) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hx := hx) (hy := hy)
  | solve | apply _root_.prox_eq_singleton_nonexpansive <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_nonexpansive <;> assumption

#print axioms recovered_3
end FirmlyNonexpansive

end



end Recovery_F_3e6b7a4aec5c75ed48e5199c
