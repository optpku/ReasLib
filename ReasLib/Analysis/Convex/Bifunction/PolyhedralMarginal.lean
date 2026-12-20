/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction.PerturbationMultiplier
public import ReasLib.Analysis.Convex.Polyhedral.Function.LinearMap
public import ReasLib.LinearAlgebra.CoordinateProjection
import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
import ReasLib.Analysis.Convex.Polyhedral.Function.Subdifferential

/-!
# Polyhedral marginals and supporting multipliers

Taking the infimum over decisions is the linear image of the joint
objective under projection onto the perturbation coordinates. The
marginal is therefore polyhedral convex whenever the joint objective
is polyhedral convex. If its value at zero is finite, negating a
subgradient there yields a supporting multiplier.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 29.
-/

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
