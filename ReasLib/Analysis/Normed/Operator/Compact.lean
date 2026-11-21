module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

public section

universe u v w

namespace ContinuousLinearMap

/-- A continuous linear operator `K` between normed spaces over a complete, locally compact,
nontrivially normed field is compact if its range `K.range` is finite-dimensional. -/
theorem isCompactOperator_of_finiteDimensional_range
    {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (h_range_fin : FiniteDimensional 𝕜 K.range) :
    IsCompactOperator K := by
  have hId := (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜) (E := K.range)).2 h_range_fin
  have hComp : (K.range.subtypeL : K.range → H₂) ∘ (id ∘ K.rangeRestrict) = (K : H₁ → H₂) := by
    funext x
    rfl
  simpa only [hComp] using (hId.comp_clm K.rangeRestrict).clm_comp K.range.subtypeL

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

/-- A continuous linear map between normed spaces is compact if and only if the closure
of the image of every bounded subset of its domain is compact. -/
theorem isCompactOperator_iff_isCompact_closure_image_of_bounded
    (K : H₁ →L[𝕜] H₂) :
    IsCompactOperator K ↔
      ∀ {S : Set H₁}, Bornology.IsBounded S → IsCompact (closure (K '' S)) := by
  constructor
  · intro hK S hS
    exact IsCompactOperator.isCompact_closure_image_of_bounded (f := K.toLinearMap) hK hS
  · intro hK
    refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image K).2 ?_
    exact ⟨Metric.closedBall (0 : H₁) 1, Metric.closedBall_mem_nhds (0 : H₁) zero_lt_one,
      hK Metric.isBounded_closedBall⟩

end ContinuousLinearMap
