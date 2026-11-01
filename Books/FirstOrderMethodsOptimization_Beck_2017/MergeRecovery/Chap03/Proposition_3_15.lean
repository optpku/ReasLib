import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_15
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import Mathlib.Analysis.Calculus.FDeriv.Norm
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

open InnerProductSpace (toDualMap)
open Metric
open scoped Gradient

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-
Proposition 3.15 is `source-facing`: the book states the Euclidean subdifferential as a subset of
`ℝ^n`, so the main declaration should use the chapter Euclidean bridge/view owner
`innerProductSubdifferentialAt`. The continuous-dual owner `subdifferentialAt` remains upstream in
Theorem 3.4 and should only appear through derived bridge lemmas, not as the main public surface
of this proposition.
-/

-- Proof sketch: for `x = 0`, this is Proposition 3.1 specialized to Euclidean space. For
-- `x ≠ 0`, the Euclidean norm is differentiable at `x`, so Theorem 3.13 identifies the owner
-- dual subdifferential with the Riesz functional of the normalized vector, and transporting back
-- along `toDualMap` gives the vector-side singleton `{(‖x‖⁻¹) • x}`.
/- Helper for Proposition 3.15: membership in the Euclidean norm subdifferential at the origin is
equivalent to the Euclidean norm bound `‖z‖ ≤ 1`. -/
lemma source0_mem_euclideanSubdifferentialAt_l2_norm_zero_iff_norm_le_one
    {z : E} :
    z ∈ innerProductSubdifferentialAt (fun y : E ↦ ‖y‖) (0 : E) ↔ ‖z‖ ≤ 1 := by
  -- Transport the owner-side norm criterion from Proposition 3.1 across the Euclidean bridge.
  rw [mem_innerProductSubdifferentialAt_iff]
  simpa [subdifferentialAt] using
    (mem_strongDualSubdifferential_norm_zero_iff (g := toDualMap ℝ E z))

/- Helper for Proposition 3.15: away from the origin, the Euclidean gradient of
`x ↦ ‖x‖` is the normalized vector `‖x‖⁻¹ • x`. -/
theorem source0_euclidean_subdifferentialAt_l2_norm_eq_piecewise (x : E) :
    innerProductSubdifferentialAt (fun y : E ↦ ‖y‖) x =
      if x = 0 then
        closedBall (0 : E) 1
      else
        {‖x‖⁻¹ • x} := by
  by_cases hx : x = 0
  · subst x
    -- At the origin, rewrite both sides to the same norm-bound membership condition.
    ext z
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      (source0_mem_euclideanSubdifferentialAt_l2_norm_zero_iff_norm_le_one (z := z))
  · -- Away from the origin, Proposition 3.14 reduces the subdifferential to the singleton of the
    -- gradient, and the explicit gradient formula supplies the normalized vector.
    have hdiff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x :=
      (contDiffAt_norm (𝕜 := ℝ) (n := 1) hx).differentiableAt one_ne_zero
    rw [if_neg hx]
    simpa [gradient_l2_norm_eq_inv_smul hx] using
      (source0_euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
        (f := fun y : E ↦ ‖y‖) convexOn_univ_norm hdiff)

/- At the origin, Proposition 3.15 identifies the Euclidean/vector-side norm subdifferential
with the closed Euclidean unit ball. -/
@[simp] theorem source0_euclidean_subdifferentialAt_l2_norm_zero_eq_closedBall :
    innerProductSubdifferentialAt (fun y : E ↦ ‖y‖) (0 : E) = closedBall (0 : E) 1 := by
  simpa using source0_euclidean_subdifferentialAt_l2_norm_eq_piecewise (0 : E)

/- Away from the origin, Proposition 3.15 identifies the Euclidean/vector-side norm
subdifferential with the singleton containing the normalized vector. -/
theorem source0_euclidean_subdifferentialAt_l2_norm_eq_singleton_of_ne_zero
    {x : E} (hx : x ≠ 0) :
    innerProductSubdifferentialAt (fun y : E ↦ ‖y‖) x = {‖x‖⁻¹ • x} := by
  simpa [hx] using source0_euclidean_subdifferentialAt_l2_norm_eq_piecewise x

end
