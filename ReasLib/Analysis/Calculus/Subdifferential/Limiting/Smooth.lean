/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic

/-!
# Strong limiting subgradients near a differentiable point

Suppose a real-valued function has a Fréchet derivative in a neighborhood
of a point and the derivative field is norm-continuous at that point.
Then the strong limiting subdifferential is the singleton containing the
base derivative. Along any sequence witnessing a limiting subgradient,
the Fréchet subgradients eventually equal the derivatives at the
corresponding points and hence converge to the base derivative.
-/

@[expose] public section

section
noncomputable section
open Set Filter Topology

/- A derivative field provided in a neighborhood and norm-continuous at the base
point makes the norm-sequential limiting
subdifferential a singleton. This is a continuous-dual statement in an arbitrary
real normed space; no completeness or finite dimensionality is required. -/
theorem strongLimitingSubdifferentialAt_eq_singleton_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : E → StrongDual ℝ E} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (D y) y) (hD : ContinuousAt D x) :
    strongLimitingSubdifferentialAt f x = {D x} := by
  ext v
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨u,hu,hfu,q,hq,hm⟩
    have he : q =ᶠ[atTop] fun n => D (u n) := by
      filter_upwards [hu.eventually hf] with n hn
      have hh := hm n
      rw [hn.frechetSubdifferentialAt_eq_singleton,mem_singleton_iff] at hh
      exact hh
    have hd : Tendsto q atTop (𝓝 (D x)) := (hD.tendsto.comp hu).congr' he.symm
    exact tendsto_nhds_unique hq hd
  · rintro rfl
    apply frechetSubdifferentialAt_subset_strongLimitingSubdifferentialAt f x
    rw [hf.self_of_nhds.frechetSubdifferentialAt_eq_singleton]
    exact mem_singleton _
