/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.AdjointImage
import ReasLib.Analysis.Convex.Conjugate.Indicator
import ReasLib.Analysis.Convex.ExtendedIndicator.Preimage

/-!
# Support functions of linear preimages

If the range of a linear map meets the relative interior of a convex set, the support
function of its preimage is the infimum of the original support function over the
corresponding adjoint fiber. Every infimum below positive infinity is attained.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 16.
-/

public section

/-- Under relative-interior feasibility, the support of a linear preimage is the
fiber infimum of the support along the adjoint. Every value below infinity is attained. -/
theorem SupportFunction.coordinate_preimage_of_mem_ri {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D : Set (Fin m → ℝ)) (hD : Convex ℝ D)
    (hri : ∃ x, A x ∈ euclideanRelativeInterior m (WithLp.ofLp ⁻¹' D)) :
    let u := fun x : Fin n → ℝ ↦ WithLp.ofLp (A (WithLp.toLp 2 x))
    let h := fun p : Fin n → ℝ ↦ fiberInfimum A.adjoint
      (fun y ↦ coordinate D (WithLp.ofLp y)) (WithLp.toLp 2 p)
    coordinate (u ⁻¹' D) = h ∧ ∀ p, h p = ⊤ ∨
      ∃ y, A.adjoint y = WithLp.toLp 2 p ∧ coordinate D (WithLp.ofLp y) = h p := by
  obtain ⟨x, hx⟩ := hri
  have h := ERealConvex.conjugate_comp_of_proper_of_mem_ri A (extendedIndicator D)
    (properConvexFunctionOn_extendedIndicator_of_mem_ri hD hx) (by
      rw [effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator]
      exact ⟨x, hx⟩)
  have happ (z : Fin m → ℝ) : ERealConvex.fenchelConjugate (extendedIndicator D) z = coordinate D z :=
    congrFun (ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate D) z
  simpa only [happ, extendedIndicator_comp, ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate]
    using h
