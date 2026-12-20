/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
public import ReasLib.LinearAlgebra.Matrix.Dual

/-!
# Subgradient inclusion under Fenchel conjugation

For closed proper convex functions on a finite-dimensional real coordinate
space, pointwise inclusion of subgradient sets is preserved by Fenchel
conjugation. The dot product identifies covectors with coordinate vectors,
and conjugation swaps the point and subgradient in each subgradient graph.
Swapping both graphs preserves their inclusion.
-/

public section

namespace ERealConvex

/-- Pointwise inclusion of subgradient fibers for closed proper convex potentials is preserved
by Fenchel conjugation, which interchanges the two coordinates of each subgradient graph. -/
lemma conjugateSubgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hsubset : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∀ xStar : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (fenchelConjugate f) xStar) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (fenchelConjugate g) xStar) := by
  intro xStar v hv
  exact (euclidean_subgradient_fenchelConjugate_iff g hclosedG hproperG v xStar).mpr
    (hsubset v ((euclidean_subgradient_fenchelConjugate_iff f hclosedF hproperF v xStar).mp hv))

end ERealConvex
