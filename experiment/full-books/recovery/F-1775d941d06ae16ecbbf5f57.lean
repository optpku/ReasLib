import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_27
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1775d941d06ae16ecbbf5f57



-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}

/-  Definition 1.27: For a vector `x` in `ℝ^n`, modeled as `Fin n → ℝ`, `sgn x` is the
coordinatewise sign vector whose `i`-th entry is `1` when `x i ≥ 0` and `-1` when `x i < 0`. -/

noncomputable def recovered_0 (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ x i then 1 else -1

/-  The coordinates of `sgn x` are `1` on nonnegative entries of `x` and `-1` on negative ones. -/

example : @recovered_0 = @_root_.sgn := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : Fin n → ℝ) (i : Fin n) :
    sgn x i = if 0 ≤ x i then 1 else -1 := by
  first
  | exact _root_.sgn_apply
  | solve | apply _root_.sgn_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_1775d941d06ae16ecbbf5f57
