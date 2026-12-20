/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Pseudononexpansive maps and monotone residuals

A map on a subset of a real inner product space is pseudononexpansive if
the squared output distance is bounded by the squared input distance plus
the squared difference of the residuals `x - T x`. Expanding the square gives
an equivalent inner-product inequality, which is monotonicity of the
singleton-valued operator associated to the residual map.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `T : D → H` on a subset `D` of a real inner product space is pseudononexpansive
when, for any two points of `D`, the squared norm of the output difference is at most the
sum of the squared norms of the input difference and the difference of the residuals
`x - T x` and `y - T y`. -/
def PseudononexpansiveOn (D : Set H) (T : D → H) : Prop :=
  ∀ x y : D,
    ‖T x - T y‖ ^ (2 : ℕ) ≤
      ‖((x : H) - y)‖ ^ (2 : ℕ) + ‖residualMap D T x - residualMap D T y‖ ^ (2 : ℕ)

namespace PseudononexpansiveOn

/-- A map on a subset of a real inner product space is pseudononexpansive exactly when
the inner product of each input difference with the corresponding residual difference
is nonnegative. Expanding the squared norm of the residual difference and canceling the
squared norm of the output difference gives this inequality. -/
theorem iff_residual_inner_nonneg {D : Set H} {T : D → H} :
    PseudononexpansiveOn D T ↔
      ∀ x y : D, 0 ≤ ⟪(x : H) - y, residualMap D T x - residualMap D T y⟫_ℝ := by
  unfold PseudononexpansiveOn
  refine forall_congr' fun x => forall_congr' fun y => ?_
  let a : H := (x : H) - y
  let b : H := T x - T y
  have hres : residualMap D T x - residualMap D T y = a - b := by
    change (((x : H) - T x) - (y - T y)) = a - b
    dsimp [a, b]
    abel_nf
  rw [hres]
  change ‖b‖ ^ (2 : ℕ) ≤ ‖a‖ ^ (2 : ℕ) + ‖a - b‖ ^ (2 : ℕ) ↔ 0 ≤ ⟪a, a - b⟫_ℝ
  have hinner : ⟪a, a - b⟫_ℝ = ‖a‖ ^ (2 : ℕ) - ⟪a, b⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith only [h, hinner, norm_sub_sq_real a b]

/-- A map `T : D → H` is pseudononexpansive exactly when its residual map `Id - T`
induces a monotone singleton-valued operator on `D`. -/
theorem iff_isMonotone_residual {D : Set H} {T : D → H} :
    PseudononexpansiveOn D T ↔
      (SetValuedOperator.ofFunction D (residualMap D T)).IsMonotone :=
  iff_residual_inner_nonneg.trans SetValuedOperator.ofFunction_isMonotone_iff.symm

end PseudononexpansiveOn
