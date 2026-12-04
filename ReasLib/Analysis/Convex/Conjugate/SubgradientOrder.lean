module

public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
public import ReasLib.LinearAlgebra.Matrix.Dual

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
