/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.AdjointImage
public import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import ReasLib.Analysis.Convex.ProperFunctionOn.LinearPrecomp

/-!
# Existence of supporting slopes under linear precomposition

Let a linear map between real coordinate spaces have range meeting the relative
interior of the effective domain of a proper convex function. If the pullback has a
supporting slope at a point, the original function has a supporting slope at the image
of that point. The proof uses the conjugate formula for linear precomposition to lift
a supporting slope through the adjoint.

Under the same hypothesis, the subdifferential of the pullback is exactly the image
under the dual map of the subdifferential at the image point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

public section

namespace ERealConvex

/-- If the range of a linear map meets the relative interior of the effective domain of
a proper convex function, a supporting slope for the pullback at a point implies that
the function has a supporting slope at its image. -/
theorem subgradientInequalitySet_nonempty_of_precomp {n m : ℕ}
    (g : (Fin m → ℝ) → EReal) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hg : ProperConvexFunctionOn Set.univ g)
    (hri : ∃ z, A z ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ g))
    {x : Fin n → ℝ}
    (hx : (subgradientInequalitySet (fun z => g (A z)) x).Nonempty) :
    (subgradientInequalitySet g (A x)).Nonempty := by
  let pullback := fun z => g (A z)
  have hp : ProperConvexFunctionOn Set.univ pullback := by
    obtain ⟨z, hz⟩ := hri
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hz
    exact properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain A hg
      (intrinsicInterior_subset hz)
  obtain ⟨s, hs⟩ := hx
  obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective s
  have hEq := (fenchelYoung_and_eq_iff_subgradient pullback hp x p).2.mpr hs
  have hpTop : fenchelConjugate pullback p ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (hp.2.2 x (Set.mem_univ x))] at hEq
    exact (EReal.coe_ne_top _ hEq.symm)
  obtain ⟨hconj, hatt⟩ := conjugate_comp_coordinate_attained A g hg.1 hri
  change fenchelConjugate pullback = _ at hconj
  rw [hconj] at hpTop hEq
  obtain ⟨q, hq, hv⟩ := hatt p (lt_top_iff_ne_top.mpr hpTop)
  refine ⟨dotProductEquiv ℝ (Fin m) q,
    (fenchelYoung_and_eq_iff_subgradient g hg (A x) q).2.mp ?_⟩
  rw [hv, A.dotProduct_coordinateAdjoint, hq]
  exact hEq

/-- When the range of a linear map meets the relative interior of the effective domain
of a proper convex function, the supporting slopes of its pullback are exactly the dual
pullbacks of the supporting slopes at the image point. -/
theorem subgradientInequalitySet_precomp_eq_dualMap_image {n m : ℕ}
    (g : (Fin m → ℝ) → EReal) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hg : ProperConvexFunctionOn Set.univ g)
    (hri : ∃ z, A z ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ g))
    (x : Fin n → ℝ) :
    subgradientInequalitySet (fun z => g (A z)) x =
      A.dualMap '' subgradientInequalitySet g (A x) := by
  let pullback := fun z => g (A z)
  have hp : ProperConvexFunctionOn Set.univ pullback := by
    obtain ⟨z, hz⟩ := hri
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hz
    exact properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain A hg
      (intrinsicInterior_subset hz)
  refine Set.Subset.antisymm ?_ ?_
  · intro s hs
    obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective s
    have hEq := (fenchelYoung_and_eq_iff_subgradient pullback hp x p).2.mpr hs
    have hpTop : fenchelConjugate pullback p ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (hp.2.2 x (Set.mem_univ x))] at hEq
      exact (EReal.coe_ne_top _ hEq.symm)
    obtain ⟨hconj, hatt⟩ := conjugate_comp_coordinate_attained A g hg.1 hri
    change fenchelConjugate pullback = _ at hconj
    rw [hconj] at hpTop hEq
    obtain ⟨q, hq, hv⟩ := hatt p (lt_top_iff_ne_top.mpr hpTop)
    refine ⟨dotProductEquiv ℝ (Fin m) q, ?_, ?_⟩
    · apply (fenchelYoung_and_eq_iff_subgradient g hg (A x) q).2.mp
      rw [hv, A.dotProduct_coordinateAdjoint, hq]
      exact hEq
    · apply LinearMap.ext
      intro u
      change dotProduct q (A u) = dotProduct p u
      rw [dotProduct_comm q (A u), A.dotProduct_coordinateAdjoint, hq, dotProduct_comm]
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_subgradientInequalitySet] at hq ⊢
    intro z
    change g (A x) + (q (A (z - x)) : EReal) ≤ g (A z)
    simpa only [map_sub] using hq (A z)

end ERealConvex
