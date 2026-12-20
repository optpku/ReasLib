/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import ReasLib.Optimization.QuasiNewton.JacobianUpdate
import ReasLib.Analysis.Calculus.Gateaux.Segment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local error estimates for quasi-Newton steps

The assumptions describe a continuously differentiable map on an open convex
Euclidean domain, with an invertible derivative at a root and a bound on how
fast the derivative can deviate from its value there. This bound controls the
linearization remainder between any two domain points. The one-step error
estimate combines the remainder at the current iterate with the Jacobian
approximation error and scales their sum by the norm of the inverse approximation.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

noncomputable section

variable {n : ℕ}

/-- A continuously differentiable Euclidean endomap `F` on an open convex domain `D`,
with a selected zero `xStar ∈ D` at which the Fréchet derivative is invertible. The
constant `gamma` bounds `‖fderiv ℝ F x - fderiv ℝ F xStar‖` by `gamma * ‖x - xStar‖`
for every `x ∈ D`. -/
structure HasQuasiNewtonLocalConvergenceAssumptions
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  open_domain : IsOpen D
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 1 F D
  xStar : EuclideanSpace ℝ (Fin n)
  xStar_mem : xStar ∈ D
  map_xStar : F xStar = 0
  fderiv_isInvertible : (fderiv ℝ F xStar).IsInvertible
  gamma : ℝ
  lipschitz_fderiv :
    ∀ x ∈ D, ‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ gamma * ‖x - xStar‖

section

variable {D : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Restrict the assumptions to an open convex subset `U` of `D` containing the selected
zero of `F`, retaining the same zero and derivative bound constant. -/
@[expose]
def HasQuasiNewtonLocalConvergenceAssumptions.restrict
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUD : U ⊆ D)
    (hUOpen : IsOpen U) (hUConvex : Convex ℝ U) (hx : h.xStar ∈ U) : HasQuasiNewtonLocalConvergenceAssumptions U F where
  open_domain := hUOpen
  convex_domain := hUConvex
  contDiffOn := h.contDiffOn.mono hUD
  xStar := h.xStar
  xStar_mem := hx
  map_xStar := h.map_xStar
  fderiv_isInvertible := h.fderiv_isInvertible
  gamma := h.gamma
  lipschitz_fderiv := fun x hxU => h.lipschitz_fderiv x (hUD hxU)

namespace HasQuasiNewtonLocalConvergenceAssumptions

/-- The explicit membership operation for the assumption bundle tests membership in `D`. -/
@[expose] def domainMembership :
    Membership (EuclideanSpace ℝ (Fin n)) (HasQuasiNewtonLocalConvergenceAssumptions D F) where
  mem _ x := x ∈ D

/-- Membership in an assumption bundle under `domainMembership` is equivalent to membership in `D`. -/
@[simp] theorem mem_iff
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) (x : EuclideanSpace ℝ (Fin n)) :
    domainMembership.mem h x ↔ x ∈ D :=
  Iff.rfl

/-- The selected zero belongs to the domain under the explicit membership operation. -/
@[simp] theorem mem_xStar
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    domainMembership.mem h h.xStar :=
  h.xStar_mem

/-- The selected zero `xStar` of `F` viewed as a point of `D`. -/
@[expose] def xStarInDomain
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) : D :=
  ⟨h.xStar, h.xStar_mem⟩

/-- The inverse of the Fréchet derivative of `F` at the selected zero `xStar`. -/
@[expose] noncomputable def referenceInverse
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ F h.xStar).inverse

/-- Coercing the selected zero from the subtype `D` recovers `xStar`. -/
@[simp] theorem coe_xStarInDomain
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    (xStarInDomain h : EuclideanSpace ℝ (Fin n)) = h.xStar :=
  rfl

/-- The selected zero represented in the subtype `D` belongs to `D` after coercion. -/
@[simp] theorem xStarInDomain_mem
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    (xStarInDomain h : EuclideanSpace ℝ (Fin n)) ∈ D :=
  h.xStar_mem

end HasQuasiNewtonLocalConvergenceAssumptions

end

/-- The derivative deviation bound at `hF.xStar` controls the two-point linearization remainder
on `D` by the distances of `u` and `v` to `hF.xStar` and the step length `‖u - v‖`. -/
lemma linearizationRemainder_le_errorControl
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ D)
    (hv : v ∈ D) :
    ‖F u - F v - (fderiv ℝ F hF.xStar) (u - v)‖ ≤
      max hF.gamma 0 * (‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖) * ‖u - v‖ := by
  let γ0 : ℝ := max hF.gamma 0
  have hGateaux :
      ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (fderiv ℝ F z) := by
    intro z hz e
    simpa [fderivWithin_of_isOpen hF.open_domain hz] using
      ((hF.contDiffOn.differentiableOn_one z hz).hasFDerivWithinAt.hasLineDerivWithinAt e)
  have hsSup_le :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F hF.xStar‖ ≤
          γ0 * (‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖) := by
    intro t ht
    have hseg_mem : v + t • (u - v) ∈ D :=
      hF.convex_domain.add_smul_sub_mem hv hu ht
    have hdev :
        ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F hF.xStar‖ ≤
          hF.gamma * ‖(v + t • (u - v)) - hF.xStar‖ :=
      hF.lipschitz_fderiv _ hseg_mem
    have ht_abs_le : |t| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have hsegment_dist :
        ‖(v + t • (u - v)) - hF.xStar‖ ≤
          ‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖ := by
      calc
        ‖(v + t • (u - v)) - hF.xStar‖
            ≤ ‖v - hF.xStar‖ + ‖t • (u - v)‖ := by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                norm_add_le (v - hF.xStar) (t • (u - v))
        _ = ‖v - hF.xStar‖ + |t| * ‖u - v‖ := by simp [norm_smul]
        _ ≤ ‖v - hF.xStar‖ + ‖u - v‖ := by
              have hmul_le : |t| * ‖u - v‖ ≤ ‖u - v‖ := by
                nlinarith [norm_nonneg (u - v)]
              linarith
        _ ≤ ‖v - hF.xStar‖ + (‖u - hF.xStar‖ + ‖v - hF.xStar‖) := by
              gcongr
              have huv :
                  u - v = (u - hF.xStar) - (v - hF.xStar) := by
                abel
              rw [huv]
              exact norm_sub_le _ _
        _ = ‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖ := by ring
    calc
      ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F hF.xStar‖
          ≤ hF.gamma * ‖(v + t • (u - v)) - hF.xStar‖ := hdev
      _ ≤ γ0 * ‖(v + t • (u - v)) - hF.xStar‖ := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ γ0 * (‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖) := by
            gcongr
  -- Plug the segmentwise derivative bound into the Gâteaux segment estimate.
  exact norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
    (F := F) (F' := fun z ↦ fderiv ℝ F z) (x := hF.xStar) (y := u) (z := v)
    (C := γ0 * (‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖))
    hF.convex_domain hGateaux hsSup_le hu hv

/-- For the local convergence assumptions `hF`, the error after a quasi-Newton step from
`x ∈ D` with invertible approximation `B` is bounded by the current iterate error times
the inverse norm and the sum of the linearization and Jacobian-approximation error factors. -/
theorem QuasiNewton.nextError_le
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D)
    (hB : B.IsInvertible) :
    ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤
      ‖B.inverse‖ *
        ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) * ‖x - hF.xStar‖) := by
  let DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F hF.xStar
  let e : EuclideanSpace ℝ (Fin n) := x - hF.xStar
  let remainder : EuclideanSpace ℝ (Fin n) := -F x + F hF.xStar + DFstar e
  have himage :
      B (quasiNewtonNextIterate F x B - hF.xStar) =
        remainder + (B - DFstar) e := by
    -- Rewrite the next-step error after applying `B`, then isolate the linearization remainder
    -- and the Jacobian approximation defect.
    calc
      B (quasiNewtonNextIterate F x B - hF.xStar)
          = B (e - B.inverse (F x)) := by
              simp [quasiNewtonNextIterate, e, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = B e - F x := by
            rw [map_sub, hB.self_apply_inverse]
      _ = DFstar e + (B - DFstar) e - F x := by
            simp [DFstar, sub_eq_add_neg, add_left_comm, add_comm]
      _ = remainder + (B - DFstar) e := by
            simp [remainder, hF.map_xStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hstep :
      quasiNewtonNextIterate F x B - hF.xStar = B.inverse (remainder + (B - DFstar) e) := by
    -- Apply the formal inverse of `B` to the exact step identity.
    have hleft :
        B.inverse (B (quasiNewtonNextIterate F x B - hF.xStar)) =
          quasiNewtonNextIterate F x B - hF.xStar := by
      simpa using hB.inverse_apply_self (quasiNewtonNextIterate F x B - hF.xStar)
    exact hleft.symm.trans <| congrArg B.inverse himage
  have hremainder :
      ‖remainder‖ ≤ max hF.gamma 0 * ‖e‖ * ‖e‖ := by
    -- The Taylor remainder estimate controls the nonlinear term at `xStar`.
    have hremainder_eq :
        remainder = -(F x - F hF.xStar - DFstar e) := by
      simp [remainder, sub_eq_add_neg]
      abel
    calc
      ‖remainder‖ = ‖F x - F hF.xStar - DFstar e‖ := by
          rw [hremainder_eq, norm_neg]
      _ ≤ max hF.gamma 0 * (‖x - hF.xStar‖ + 2 * ‖hF.xStar - hF.xStar‖) * ‖x - hF.xStar‖ := by
            exact linearizationRemainder_le_errorControl F hF hx hF.xStar_mem
      _ = max hF.gamma 0 * ‖e‖ * ‖e‖ := by simp [e]
  have hdefect :
      ‖(B - DFstar) e‖ ≤ ‖B - DFstar‖ * ‖e‖ :=
    (B - DFstar).le_opNorm e
  have hfactor :
      ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - DFstar‖) * ‖x - hF.xStar‖) =
        max hF.gamma 0 * ‖e‖ * ‖e‖ + ‖B - DFstar‖ * ‖e‖ := by
    calc
      ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - DFstar‖) * ‖x - hF.xStar‖)
          = (max hF.gamma 0 * ‖x - hF.xStar‖) * ‖x - hF.xStar‖ +
              ‖B - DFstar‖ * ‖x - hF.xStar‖ := by
                rw [add_mul]
      _ = max hF.gamma 0 * ‖e‖ * ‖e‖ + ‖B - DFstar‖ * ‖e‖ := by
            simp [e]
  -- Put the exact step identity and the two norm bounds together.
  calc
    ‖quasiNewtonNextIterate F x B - hF.xStar‖ = ‖B.inverse (remainder + (B - DFstar) e)‖ := by
        rw [hstep]
    _ ≤ ‖B.inverse‖ * ‖remainder + (B - DFstar) e‖ := B.inverse.le_opNorm _
    _ ≤ ‖B.inverse‖ * (‖remainder‖ + ‖(B - DFstar) e‖) := by
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖B.inverse‖ * (max hF.gamma 0 * ‖e‖ * ‖e‖ + ‖B - DFstar‖ * ‖e‖) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hremainder hdefect) (norm_nonneg _)
    _ = ‖B.inverse‖ * ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - DFstar‖) * ‖x - hF.xStar‖) := by
          rw [hfactor]
