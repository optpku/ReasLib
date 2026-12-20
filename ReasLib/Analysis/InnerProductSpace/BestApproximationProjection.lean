/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.FixedPoints.Defs
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
import ReasLib.Analysis.InnerProductSpace.ProjectionInequalities
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Firm nonexpansiveness of metric projection

For two nearest points in a convex set, the squared norm of their difference
is bounded by its inner product with the difference of the original points.
Consequently, the metric projection `P` onto a nonempty closed convex set in a
real Hilbert space is firmly nonexpansive. Its residual `Id - P` is firmly
nonexpansive and its reflector `2P - Id` is nonexpansive. The fixed points of
`P` are exactly the target set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 4.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Best approximations from a convex set satisfy the firm nonexpansiveness bound
whenever both nearest points exist. -/
theorem IsBestApproximation.norm_sq_sub_le_inner {C : Set E} (hC : Convex ℝ C)
    {x y p q : E} (hp : IsBestApproximation x C p) (hq : IsBestApproximation y C q) :
    ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (x - y) := by
  obtain ⟨hpC, hpv⟩ := (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC).1 hp
  obtain ⟨hqC, hqv⟩ := (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC).1 hq
  rw [real_inner_comm]
  apply InnerProductSpace.norm_sub_sq_le_inner_sub_of_residuals
  exact add_nonpos (by rw [real_inner_comm]; exact hpv q hqC)
    (by rw [real_inner_comm]; exact hqv p hpC)

namespace SubtypeFirmness

/-- For the canonical metric projection `P` onto a nonempty closed convex subset of a real
Hilbert space, the residual `Id - P` is firmly nonexpansive and the reflector `2P - Id` is
`1`-Lipschitz, with both maps defined on the universal subtype. -/
theorem projectionPoint_residual_firm_and_reflected_lipschitz [CompleteSpace E] {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    let P : ↥(Set.univ : Set E) → E := fun x ↦
      projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) (x : E)
    FirmlyNonexpansiveOn (Set.univ : Set E) (residualMap (Set.univ : Set E) P) ∧
      LipschitzWith 1 (reflectedMap (Set.univ : Set E) P) := by
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  let P : ↥(Set.univ : Set E) → E := fun x ↦ projectionPoint C hC (x : E)
  have hP : FirmlyNonexpansiveOn (Set.univ : Set E) P := by
    apply (firmlyNonexpansiveOn_univ_iff_norm_sq_le_inner (T := projectionPoint C hC)).2
    intro x y
    exact IsBestApproximation.norm_sq_sub_le_inner hC_convex
      (projectionPoint_isBestApproximation C hC x) (projectionPoint_isBestApproximation C hC y)
  exact ⟨(firmlyNonexpansiveOn_residualMap_iff (Set.univ : Set E) P).2 hP,
    (lipschitzWith_reflectedMap_iff (Set.univ : Set E) P).2 hP⟩

end SubtypeFirmness

/-- The metric projection onto a nonempty closed convex subset of a real Hilbert space is firmly
nonexpansive. The best-approximation inequalities at the two projected points give the
squared-norm bound for their difference. -/
theorem firmlyNonexpansive_projectionPoint_of_nonempty_isClosed_convex
    [CompleteSpace E] {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    SubtypeFirmness.FirmlyNonexpansive
      (projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)) := by
  rw [SubtypeFirmness.firmlyNonexpansive_iff_norm_sq_le_inner]
  intro x y
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  exact IsBestApproximation.norm_sq_sub_le_inner hC_convex
    (projectionPoint_isBestApproximation C hC x) (projectionPoint_isBestApproximation C hC y)

/-- The fixed points of the metric projection onto a nonempty closed convex set in a real Hilbert
space are exactly the members of the set. The projection takes values in the set and fixes
each member. -/
theorem fixedPoints_projectionPoint_eq [CompleteSpace E] {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    Function.fixedPoints
      (projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex)) = C := by
  let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
  ext x
  rw [Function.mem_fixedPoints_iff]
  constructor
  · intro hx
    rw [← hx]
    exact projectionPoint_mem C hC x
  · exact hC.projectionPoint_eq_self_of_mem

/-- The fixed-point set of the metric projection onto a nonempty closed convex set in a real
Hilbert space is closed because it equals the target set. -/
theorem isClosed_fixedPoints_projectionPoint [CompleteSpace E] {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    IsClosed (Function.fixedPoints
      (projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex))) := by
  rw [fixedPoints_projectionPoint_eq hC_nonempty hC_closed hC_convex]
  exact hC_closed

/-- The fixed-point set of the metric projection onto a nonempty closed convex set in a real
Hilbert space is convex because it equals the target set. -/
theorem convex_fixedPoints_projectionPoint [CompleteSpace E] {C : Set E}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    Convex ℝ (Function.fixedPoints
      (projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex))) := by
  rw [fixedPoints_projectionPoint_eq hC_nonempty hC_closed hC_convex]
  exact hC_convex
