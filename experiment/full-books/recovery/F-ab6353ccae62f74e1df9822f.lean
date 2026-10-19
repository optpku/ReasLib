import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ab6353ccae62f74e1df9822f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

open WithLp (toLp)
open scoped BigOperators

noncomputable section

section

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "x₀" => (!₂[2, 3, -2, 1] : E)
local notation "y₀" => (!₂[2, 3, 0, 0] : E)
local notation "z₀" => (!₂[0, 3, -2, 0] : E)

                                                                                          
                                                                                           
                                                                                              
                                                                                                 
                                                               

                                                                                               

private theorem recovered_0 :
    sum_k_largest_abs 2 x₀ = 5 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72.0.sum_k_largest_abs_two_example")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72.0.sum_k_largest_abs_two_example") <;> assumption

#print axioms recovered_0

private theorem recovered_1 (S : Finset (Fin 4))
    (hS : S.card = 2 ∧
      S.sum (fun i ↦ |x₀ i|) = 5) :
    S = ({0, 1} : Finset (Fin 4)) ∨ S = {1, 2} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72.0.top_supports_two_example")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72.0.top_supports_two_example") (S := S) (hS := hS)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_72.0.top_supports_two_example") <;> assumption

#print axioms recovered_1

theorem recovered_2 :
    P[toLp 2 '' C_[2]] !₂[(2 : ℝ), 3, -2, 1] =
      {!₂[(2 : ℝ), 3, 0, 0], !₂[(0 : ℝ), 3, -2, 0]} := by
  first
  | exact _root_.projection_mapping_sSparseVectors_two_example_eq_two_point_set
  | solve | apply _root_.projection_mapping_sSparseVectors_two_example_eq_two_point_set <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_ab6353ccae62f74e1df9822f
