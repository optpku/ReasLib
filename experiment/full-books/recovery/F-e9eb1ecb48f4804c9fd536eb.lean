import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_12
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Dual
import ReasLib.Analysis.Convex.PolarCone
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e9eb1ecb48f4804c9fd536eb




                                                                               

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                            
                                                   

def recovered_0 (K : Set E) : PointedCone ℝ (Module.Dual ℝ E) :=
  -PointedCone.dual (Module.Dual.eval ℝ E) K

                                                                                  

example : @recovered_0 = (by first | exact @_root_.polar_cone | (apply _root_.polar_cone <;> assumption) | (intros; apply _root_.polar_cone <;> assumption)) := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 (K : Set E) (y : Module.Dual ℝ E) :
    y ∈ polar_cone K ↔ ∀ x ∈ K, y x ≤ 0 := by
  first
  | exact _root_.mem_polar_cone
  | exact _root_.mem_polar_cone (K := K) (y := y)
  | solve | apply _root_.mem_polar_cone <;> assumption
  | solve | symm; apply _root_.mem_polar_cone <;> assumption

#print axioms recovered_1

lemma recovered_2 (K : Set E) :
    polar_cone K = -PointedCone.dual (Module.Dual.eval ℝ E) K := by
  first
  | exact _root_.polar_cone_eq_neg_dual
  | exact _root_.polar_cone_eq_neg_dual (K := K)
  | solve | apply _root_.polar_cone_eq_neg_dual <;> assumption
  | solve | symm; apply _root_.polar_cone_eq_neg_dual <;> assumption

#print axioms recovered_2
end



end Recovery_F_e9eb1ecb48f4804c9fd536eb
