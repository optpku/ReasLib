/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic

/-!
# Dual representation of limiting vector subgradients

The inner product map sends each sequential limiting vector subgradient
to a strong limiting subgradient in the continuous dual. In a complete
real inner product space, the inverse Riesz isometry lifts the entire
sequence of dual witnesses back to vectors, so the vector subdifferential
is exactly the preimage of the strong limiting subdifferential.
-/

@[expose] public section

section

open Set Filter Topology InnerProductSpace


section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → ℝ} {x v : H}

theorem mem_strongLimitingSubdifferentialAt_toDualMap (hv : v ∈ innerProductLimitingSubdifferentialAt f x) :
    toDualMap ℝ H v ∈ strongLimitingSubdifferentialAt f x := by
  obtain ⟨u,hu,hfu,w,hw,hm⟩ := hv
  exact ⟨u,hu,hfu,fun n => toDualMap ℝ H (w n),
    (toDualMap ℝ H).continuous.continuousAt.tendsto.comp hw,hm⟩

theorem mem_innerProductLimitingSubdifferentialAt_iff [CompleteSpace H] :
    v ∈ innerProductLimitingSubdifferentialAt f x ↔
      toDualMap ℝ H v ∈ strongLimitingSubdifferentialAt f x := by
  constructor
  · exact mem_strongLimitingSubdifferentialAt_toDualMap
  · rintro ⟨u,hu,hfu,q,hq,hm⟩
    change Tendsto q atTop (𝓝 (toDual ℝ H v)) at hq
    refine ⟨u,hu,hfu,fun n => (toDual ℝ H).symm (q n),?_,?_⟩
    · have h := (toDual ℝ H).symm.continuous.continuousAt.tendsto.comp hq
      simpa using! h
    · intro n
      change toDual ℝ H ((toDual ℝ H).symm (q n)) ∈ frechetSubdifferentialAt f (u n)
      simpa using! hm n
end InnerProduct

