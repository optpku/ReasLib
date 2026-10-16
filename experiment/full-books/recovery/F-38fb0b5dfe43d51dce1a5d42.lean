import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_38fb0b5dfe43d51dce1a5d42



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Proof sketch: pass to the affine span of `C`, where `intrinsicInterior ℝ C` becomes the ordinary
-- interior and, in finite dimension, `closure C` agrees with the intrinsic closure. Then apply the
-- ambient convex-topology theorem `Convex.combo_interior_closure_mem_interior` in that affine-span
-- model and transport the result back to `E`.
/-  Lemma 5.23: line segment principle for relative interior. If `C` is convex, `x` lies in the
relative interior of `C`, `y` lies in the closure of `C`, and `0 < t ≤ 1`, then
`t • x + (1 - t) • y` also lies in the relative interior of `C`. -/

theorem Convex.recovered_0 {C : Set E} (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ closure C) {t : ℝ}
    (ht_pos : 0 < t) (ht_le_one : t ≤ 1) :
    t • x + (1 - t) • y ∈ intrinsicInterior ℝ C := by
  first
  | exact _root_.Convex.combo_intrinsicInterior_closure_mem_intrinsicInterior
  | solve | apply _root_.Convex.combo_intrinsicInterior_closure_mem_intrinsicInterior <;> assumption

#print axioms Convex.recovered_0
end



end Recovery_F_38fb0b5dfe43d51dce1a5d42
