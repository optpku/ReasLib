import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e9eb1ecb48f4804c9fd536eb




-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Definition 2.12: the polar cone of a set `K ⊆ E` is the pointed cone of dual vectors `y`
whose pairing with every `x ∈ K` is nonpositive. -/

def recovered_0 (K : Set E) : PointedCone ℝ (Module.Dual ℝ E) :=
  -PointedCone.dual (Module.Dual.eval ℝ E) K

/-  Membership in the polar cone means being nonpositive on every point of `K`. -/

example : @recovered_0 = @_root_.polar_cone := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 (K : Set E) (y : Module.Dual ℝ E) :
    y ∈ polar_cone K ↔ ∀ x ∈ K, y x ≤ 0 := by
  first
  | exact _root_.mem_polar_cone
  | solve | apply _root_.mem_polar_cone <;> assumption

#print axioms recovered_1

lemma recovered_2 (K : Set E) :
    polar_cone K = -PointedCone.dual (Module.Dual.eval ℝ E) K := by
  first
  | exact _root_.polar_cone_eq_neg_dual
  | solve | apply _root_.polar_cone_eq_neg_dual <;> assumption

#print axioms recovered_2
end



end Recovery_F_e9eb1ecb48f4804c9fd536eb
