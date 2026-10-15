import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_25
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2b47ab6badfa4e8fc38d7249



-- Declarations for this item will be appended below by the statement pipeline.

section

variable (n : ℕ)

/- Definition 1.25: for a vector `x` in `ℝ^n`, modeled as `Fin n → ℝ`, the nonnegative part
`[x]_+` is the canonical positive-part operation `x⁺`. -/
#check ((·⁺) : (Fin n → ℝ) → Fin n → ℝ)

variable {n : ℕ}

-- Proof sketch: unfold the canonical positive part `x⁺ = x ⊔ 0`; on the pointwise lattice
-- `Fin n → ℝ`, evaluation at a coordinate turns this into the scalar supremum `max (x i) 0`.
/-  The coordinates of the positive part of `x` are the maxima of the coordinates of `x` with `0`.
-/

theorem recovered_0 (x : Fin n → ℝ) (i : Fin n) :
    x⁺ i = max (x i) 0 := by
  first
  | exact _root_.posPart_apply
  | solve | apply _root_.posPart_apply <;> assumption

#print axioms recovered_0
end



end Recovery_F_2b47ab6badfa4e8fc38d7249
