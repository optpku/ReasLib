/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Inverse
public import ReasLib.Analysis.Convex.Conjugate.Primal
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.NormNum

/-!
# Differentiating the Hessian of a Fenchel conjugate

A continuous local branch that inverts the primal gradient has derivative
given by the inverse primal Hessian when that Hessian is invertible. If the
dual Hessian `H` equals this inverse along the branch, its derivative in
direction `h` is the negative composition of `H`, the primal Hessian
derivative in direction `H h`, and `H` again. The formula is given both on an
open finite dual domain and for derivatives within that domain.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 5.
-/

public section

open Filter
open scoped ConvexAnalysis Gradient WithTopConvexAnalysis

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let the primal real part be `C²` on the interior of its effective domain. A branch
through that interior that is continuous and locally right-inverts the primal gradient at a
finite dual slope has derivative equal to the inverse primal Hessian at the branch point,
provided that Hessian is invertible. -/
theorem fenchelBranch_hasFDerivAt
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_continuousAt :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → ContinuousAt xStar s)
    (hxStar_local_rightInverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → ∀ᶠ t in nhds s, ∇ (withTopRealPart f) (xStar t) = t)
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    {s : E} (hs : s ∈ finite_domain (f⋆)) :
    HasFDerivAt xStar ((hessian (withTopRealPart f) (xStar s)).inverse) s := by
  obtain ⟨e, he⟩ := hxStar_hessian_invertible hs
  have hfAt := hf_contDiff.contDiffAt (isOpen_interior.mem_nhds (hxStar_mem hs))
  have hgrad := hfAt.differentiableAt_gradient_of_two.hasFDerivAt
  rw [← hessian_def, ← he] at hgrad
  have hbranch := HasFDerivAt.of_local_left_inverse
    (hxStar_continuousAt hs) hgrad (hxStar_local_rightInverse hs)
  rw [← ContinuousLinearMap.inverse_equiv e, he] at hbranch
  exact hbranch

/-- A branch that converges within the primal interior and right-inverts the
`C¹` primal gradient within the finite dual domain has a within derivative given by the
inverse primal Hessian. If that inverse is the dual Hessian, it gives the branch derivative. -/
private theorem fenchelBranch_hasFDerivWithinAt
    {f : E → WithTop ℝ} {xStar : E → E} {s : E}
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃t : E⦄, t ∈ finite_domain (f⋆) → xStar t ∈ interior (dom f))
    (hxStar_gradient_eq :
      ∀ ⦃t : E⦄, t ∈ finite_domain (f⋆) →
        ∇ (withTopRealPart f) (xStar t) = t)
    (hxStar_hessian_invertible :
      ∀ ⦃t : E⦄, t ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar t)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃t : E⦄, t ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) t =
          (hessian (withTopRealPart f) (xStar t)).inverse)
    (hs : s ∈ finite_domain (f⋆))
    (hxStar_tendsto :
      Filter.Tendsto xStar (nhdsWithin s (finite_domain (f⋆)))
        (nhdsWithin (xStar s) (interior (dom f)))) :
    HasFDerivWithinAt xStar (hessian (extendedRealRealPart (f⋆)) s) (finite_domain (f⋆)) s := by
  obtain ⟨e, he⟩ := hxStar_hessian_invertible hs
  have hfAt := hf_contDiff.contDiffAt (isOpen_interior.mem_nhds (hxStar_mem hs))
  have hgrad := hfAt.differentiableAt_gradient_of_two.hasFDerivAt
  rw [← hessian_def, ← he] at hgrad
  have hrightInv : ∀ᶠ t in nhdsWithin s (finite_domain (f⋆)),
      ∇ (withTopRealPart f) (xStar t) = t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hxStar_gradient_eq ht
  have hbranch :=
    HasFDerivWithinAt.of_local_left_inverse hxStar_tendsto hgrad.hasFDerivWithinAt hs hrightInv
  rw [← ContinuousLinearMap.inverse_equiv e, he, ← hdual_hessian_eq_inverse hs] at hbranch
  exact hbranch

/-- Suppose the primal real part is `C³` on the interior and the dual Hessian
is the inverse of the invertible primal Hessian along `xStar`. At a finite dual slope with
unique within derivative, if the branch derivative is the dual Hessian `H`, the derivative
of the dual Hessian in direction `h` is the negative composition of `H`, the derivative of
the primal Hessian in direction `H h`, and `H`. -/
theorem fenchel_hessian_fderivWithin_of_branch
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hunique : UniqueDiffWithinAt ℝ (finite_domain (f⋆)) s)
    (hxStar_hasFDerivWithinAt :
      HasFDerivWithinAt xStar (hessian (extendedRealRealPart (f⋆)) s) (finite_domain (f⋆)) s)
    (h : E) :
    fderivWithin ℝ (hessian (extendedRealRealPart (f⋆))) (finite_domain (f⋆)) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))) := by
  have hfAt := hf_contDiff.contDiffAt (isOpen_interior.mem_nhds (hxStar_mem hs))
  obtain ⟨D, hD, hD_apply⟩ := hfAt.hasFDerivAt_hessian_inverse (hxStar_hessian_invertible hs)
  have hdual_eq :
      hessian (extendedRealRealPart (f⋆)) =ᶠ[nhdsWithin s (finite_domain (f⋆))]
        fun t ↦ (hessian (withTopRealPart f) (xStar t)).inverse := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hdual_hessian_eq_inverse ht
  have hcomp : HasFDerivWithinAt (fun t ↦ (hessian (withTopRealPart f) (xStar t)).inverse)
      (D.comp (hessian (extendedRealRealPart (f⋆)) s)) (finite_domain (f⋆)) s :=
    hD.comp_hasFDerivWithinAt s hxStar_hasFDerivWithinAt
  rw [hdual_eq.fderivWithin_eq_of_mem hs, hcomp.fderivWithin hunique,
    ContinuousLinearMap.comp_apply, hD_apply]
  exact congrArg (fun A : E →L[ℝ] E => -(A.comp
    ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
      (hessian (extendedRealRealPart (f⋆)) s h)).comp A)))
    (hdual_hessian_eq_inverse hs).symm

/-- On an open finite dual domain, suppose the dual Hessian equals the inverse
of the invertible primal Hessian along a branch in the `C³` primal interior. If the branch
has ambient derivative `H` equal to the dual Hessian at `s`, the ambient derivative of the
dual Hessian in direction `h` is the negative composition of `H`, the derivative of the
primal Hessian in direction `H h`, and `H`. -/
theorem fenchel_hessian_fderiv_of_isOpen
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    (hdom_open : IsOpen (finite_domain (f⋆)))
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hxStar_hasFDerivAt :
      HasFDerivAt xStar (hessian (extendedRealRealPart (f⋆)) s) s)
    (h : E) :
    fderiv ℝ (hessian (extendedRealRealPart (f⋆))) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))) := by
  rw [← fderivWithin_of_isOpen hdom_open hs]
  exact fenchel_hessian_fderivWithin_of_branch
    hf_contDiff hxStar_mem hxStar_hessian_invertible hdual_hessian_eq_inverse hs
    (hdom_open.uniqueDiffWithinAt hs) hxStar_hasFDerivAt.hasFDerivWithinAt h

/-- Let `xStar` be an interior Fenchel-support maximizing branch satisfying
stationarity on the finite dual domain. Suppose the primal real part is `C³` on its interior
and the dual Hessian equals the inverse of the invertible primal Hessian along the branch.
At a slope `s` where the within derivative is unique and `xStar` converges within the primal
interior, the dual Hessian derivative in direction `h` is the negative composition of the
dual Hessian `H`, the primal Hessian derivative in direction `H h`, and `H`. -/
theorem fenchel_hessian_fderivWithin
    {f : E → WithTop ℝ} {xStar : E → E}
    (hf_contDiff : ContDiffOn ℝ 3 (withTopRealPart f) (interior (dom f)))
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_gradient_eq :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        ∇ (withTopRealPart f) (xStar s) = s)
    (hxStar_hessian_invertible :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        (hessian (withTopRealPart f) (xStar s)).IsInvertible)
    (hdual_hessian_eq_inverse :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        hessian (extendedRealRealPart (f⋆)) s =
          (hessian (withTopRealPart f) (xStar s)).inverse)
    {s : E} (hs : s ∈ finite_domain (f⋆))
    (hunique : UniqueDiffWithinAt ℝ (finite_domain (f⋆)) s)
    (hxStar_tendsto :
      Filter.Tendsto xStar (nhdsWithin s (finite_domain (f⋆)))
        (nhdsWithin (xStar s) (interior (dom f))))
    (h : E) :
    fderivWithin ℝ (hessian (extendedRealRealPart (f⋆))) (finite_domain (f⋆)) s h =
      -((hessian (extendedRealRealPart (f⋆)) s).comp
        ((fderiv ℝ (hessian (withTopRealPart f)) (xStar s)
            ((hessian (extendedRealRealPart (f⋆)) s) h)).comp
          (hessian (extendedRealRealPart (f⋆)) s))) := by
  have hbranch := fenchelBranch_hasFDerivWithinAt
    (hf_contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
    hxStar_mem hxStar_gradient_eq hxStar_hessian_invertible hdual_hessian_eq_inverse hs
    hxStar_tendsto
  exact fenchel_hessian_fderivWithin_of_branch
    hf_contDiff hxStar_mem hxStar_hessian_invertible hdual_hessian_eq_inverse hs hunique hbranch h

end ConvexAnalysis
