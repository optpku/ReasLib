/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.RCLike.Basic
import ReasLib.Analysis.InnerProductSpace.Pseudoinverse

/-!
# Compact linear operators and their ranges

A continuous linear operator is compact exactly when images of bounded
sets have compact closure. Over a complete locally compact normed field,
a finite-dimensional range suffices for compactness. For a compact operator
between Hilbert spaces, a closed range is finite-dimensional. An
infinite-dimensional range is therefore nonclosed and proper.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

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

section NormedField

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

end NormedField

section RCLike

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- A compact continuous linear operator between complete inner product spaces with closed
range has finite-dimensional range. -/
theorem finiteDimensional_range_of_compact_of_isClosed
    (K : H₁ →L[𝕜] H₂) (hK : IsCompactOperator K) (hclosed : IsClosed (Set.range K)) :
    FiniteDimensional 𝕜 K.range := by
  let Kr : H₁ →L[𝕜] K.range := K.codRestrict K.range (fun x ↦ ⟨x, rfl⟩)
  let Kp : H₂ →L[𝕜] H₁ := K.pseudoInverseOfClosedRange hclosed
  have hKr : IsCompactOperator Kr :=
    hK.codRestrict (fun x ↦ show K x ∈ K.range from ⟨x, rfl⟩) hclosed
  have h_comp : IsCompactOperator (Kr.comp (Kp.comp K.range.subtypeL)) :=
    hKr.comp_clm (Kp.comp K.range.subtypeL)
  have h_comp_eq : Kr.comp (Kp.comp K.range.subtypeL) = ContinuousLinearMap.id 𝕜 K.range := by
    ext1 y
    apply Subtype.ext
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.id_apply]
    have h_pseudo : Kp ↑y = (K.kerOrthogonalEquivRange.symm y : H₁) :=
      K.pseudoInverseOfClosedRange_apply_of_mem_range hclosed y.property
    rw [h_pseudo]
    change K (K.kerOrthogonalEquivRange.symm y : H₁) = (y : H₂)
    simpa only [kerOrthogonalRangeRestrict_apply] using
      congrArg (fun z : K.range ↦ (z : H₂)) (K.kerOrthogonalEquivRange_symm_apply y)
  exact FiniteDimensional.of_isCompactOperator_id (by
    simpa only [h_comp_eq, ContinuousLinearMap.coe_id'] using h_comp)

/-- A compact continuous linear operator between complete inner product spaces with
infinite-dimensional range is not surjective. -/
theorem not_surjective_of_compact_of_infiniteDimensional_range
    (K : H₁ →L[𝕜] H₂) (hK : IsCompactOperator K)
    (h_range_inf : ¬ FiniteDimensional 𝕜 K.range) :
    ¬ Function.Surjective K := by
  intro hsurj
  have hclosed : IsClosed (Set.range K) := by
    rw [Set.range_eq_univ.2 hsurj]
    exact isClosed_univ
  exact h_range_inf (K.finiteDimensional_range_of_compact_of_isClosed hK hclosed)

/-- A compact continuous linear operator between complete inner product spaces with
infinite-dimensional range has nonclosed range. -/
theorem not_isClosed_range_of_compact_of_infiniteDimensional_range
    (K : H₁ →L[𝕜] H₂) (hK : IsCompactOperator K)
    (h_range_inf : ¬ FiniteDimensional 𝕜 K.range) :
    ¬ IsClosed (Set.range K) := by
  intro hclosed
  exact h_range_inf (K.finiteDimensional_range_of_compact_of_isClosed hK hclosed)

end RCLike

end ContinuousLinearMap
