import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aae76548604514e43988ff52

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

open scoped Gradient

noncomputable section

                                                                                         
                                                                                             
                                                                                                
                                            

                                                                                 

theorem recovered_0 :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (3 : ℕ)) := by
  first
  | exact _root_.strictConvexOn_cube_Ioi
  | solve | apply _root_.strictConvexOn_cube_Ioi <;> assumption

#print axioms recovered_0

private theorem recovered_1 :
    B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 3 1 = 20 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_3_1")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_3_1") <;> assumption

#print axioms recovered_1

private theorem recovered_2 :
    B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 3 2 = 7 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_3_2")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_3_2") <;> assumption

#print axioms recovered_2

private theorem recovered_3 :
    B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 2 1 = 4 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_2_1")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_3.0.bregmanDistance_cube_2_1") <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 3 1 >
      B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 3 2 +
        B[Function.toEReal (fun x : ℝ ↦ x ^ (3 : ℕ))] 2 1 := by
  first
  | exact _root_.cube_bregman_triangle_counterexample
  | solve | apply _root_.cube_bregman_triangle_counterexample <;> assumption

#print axioms recovered_4

theorem recovered_5 :
    ∃ ω : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) ω ∧
        ∃ x y z : ℝ,
          0 < x ∧
            0 < y ∧
              0 < z ∧
                B[ω] x z > B[ω] x y + B[ω] y z := by
  first
  | exact _root_.exists_strictly_convex_bregman_triangle_counterexample
  | solve | apply _root_.exists_strictly_convex_bregman_triangle_counterexample <;> assumption

#print axioms recovered_5


end


end Recovery_F_aae76548604514e43988ff52
