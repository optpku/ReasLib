module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction.PerturbationMultiplier
public import ReasLib.Analysis.Convex.Polyhedral.Function.LinearMap
public import ReasLib.LinearAlgebra.CoordinateProjection
import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
import ReasLib.Analysis.Convex.Polyhedral.Function.Subdifferential

public section

namespace Bifunction

variable {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)

/-- The marginal is the infimum of the coordinate graph function along the fibers
of the projection onto the perturbation coordinates. -/
theorem marginal_eq_graphProjection :
    marginalValue F = imageUnderLinearMap projXLinearMap (bifunctionGraphFunction F) := by
  have hproj : (projXLinearMap (n := m) (m := n)) =
      projectionLinearMap (Nat.le_add_right m n) := by
    ext w i
    rfl
  funext u
  rw [hproj, imageUnderLinearMap, projectionFiber_eq_sectionRange, marginalValue]

/-- The marginal of a bifunction with a polyhedral convex graph function is polyhedral convex. -/
theorem marginal_polyhedral_of_graph
    (hgraph : IsPolyhedralConvexFunction (m + n) (bifunctionGraphFunction F)) :
    IsPolyhedralConvexFunction m (marginalValue F) := by
  rw [marginal_eq_graphProjection]
  exact hgraph.linear_image projXLinearMap

/-- A bifunction with a polyhedral convex graph function and a finite marginal at zero
has a supporting multiplier, obtained by negating a coordinate supporting slope. -/
theorem exists_multiplier_of_polyhedralGraph
    (hgraph : IsPolyhedralConvexFunction (m + n) (bifunctionGraphFunction F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥) :
    ∃ uStar, ERealFunction.IsSupportingMultiplier (marginalValue F)
      (dotProductEquiv ℝ (Fin m) uStar) := by
  obtain ⟨g, hg⟩ := (marginal_polyhedral_of_graph F hgraph).subgradientInequalitySet_nonempty hfin
  refine ⟨-(dotProductEquiv ℝ (Fin m)).symm g,
    (ERealFunction.isSupportingMultiplier_iff_neg_mem_slopeSet hfin _).2 ?_⟩
  simpa using hg

end Bifunction
