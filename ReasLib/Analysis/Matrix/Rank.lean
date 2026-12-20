/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Operator.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

/-! # Lower semicontinuity of matrix rank -/

public section

open Filter Topology

/-- Rank cannot drop below its limit value near any point of convergence. -/
theorem Filter.Tendsto.eventually_matrix_rank_ge
    {𝕜 m n α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [Fintype m] [Fintype n] {l : Filter α}
    {A : α → Matrix m n 𝕜} {B : Matrix m n 𝕜} (h : Tendsto A l (𝓝 B)) :
    ∀ᶠ t in l, B.rank ≤ (A t).rank := by
  classical
  let L : Matrix m n 𝕜 →ₗ[𝕜] ((n → 𝕜) →L[𝕜] (m → 𝕜)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  have hl := ((L.continuous_of_finiteDimensional.tendsto B).comp h).eventually_finrank_range_ge
  exact hl

end
