/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Representation
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Smooth

/-!
# Smooth calculus for limiting vector subgradients

A real-valued function whose Fréchet derivatives are represented by a vector
field continuous at the base point has a singleton limiting subdifferential
there. Adding such a differentiable function translates the limiting
subdifferential by its derivative vector at the base point. Both results
apply in real inner product spaces, including incomplete ones.
-/

@[expose] public section

section

open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : E → ℝ} {x z v : E}

private theorem vector_frechet_singleton (hf : HasFDerivAt f (toDualMap ℝ E v) x) :
    innerProductFrechetSubdifferentialAt f x = {v} := by
  ext z
  change toDualMap ℝ E z ∈ frechetSubdifferentialAt f x ↔ z = v
  rw [hf.frechetSubdifferentialAt_eq_singleton]
  simpa only [mem_singleton_iff] using (toDualMap ℝ E).injective.eq_iff

private theorem vector_frechet_add_iff (hg : HasFDerivAt g (toDualMap ℝ E v) x) :
    z ∈ innerProductFrechetSubdifferentialAt (f+g) x ↔
      z-v ∈ innerProductFrechetSubdifferentialAt f x := by
  change toDualMap ℝ E z ∈ frechetSubdifferentialAt (f+g) x ↔
    toDualMap ℝ E (z-v) ∈ frechetSubdifferentialAt f x
  rw [map_sub]
  exact hg.mem_frechetSubdifferentialAt_add_iff

/- Pointwise provided vector derivatives with a derivative field continuous at the base point
make the sequential limiting subdifferential a singleton. Completeness is not required. -/
theorem innerProductLimitingSubdifferentialAt_eq_singleton {grad : E → E}
    (hf : ∀ y, HasFDerivAt f (toDualMap ℝ E (grad y)) y) (hgrad : ContinuousAt grad x) :
    innerProductLimitingSubdifferentialAt f x = {grad x} := by
  ext w
  rw [mem_singleton_iff]
  constructor
  ·
    intro hw
    have hm := mem_strongLimitingSubdifferentialAt_toDualMap hw
    have hD : ContinuousAt (fun y => toDualMap ℝ E (grad y)) x :=
      (toDualMap ℝ E).continuous.continuousAt.comp hgrad
    rw [strongLimitingSubdifferentialAt_eq_singleton_of_hasFDerivAt
      (Eventually.of_forall hf) hD,mem_singleton_iff] at hm
    exact (toDualMap ℝ E).injective hm
  · rintro rfl
    apply innerProductFrechetSubdifferentialAt_subset_limiting f x
    rw [vector_frechet_singleton (hf x)]
    exact mem_singleton _

/- Smooth perturbations translate the vector limiting set, preserving the value-convergent
witness sequence. Only continuity of the supplied derivative field at the base point is used. -/
theorem mem_innerProductLimitingSubdifferentialAt_add_iff {grad : E → E}
    (hg : ∀ y, HasFDerivAt g (toDualMap ℝ E (grad y)) y) (hgrad : ContinuousAt grad x) :
    z ∈ innerProductLimitingSubdifferentialAt (f+g) x ↔
      z-grad x ∈ innerProductLimitingSubdifferentialAt f x := by
  constructor
  · rintro ⟨a,ha,hfa,b,hb,hmem⟩
    have hgu := (hg x).continuousAt.tendsto.comp ha
    have hval : Tendsto (fun n => f (a n)) atTop (𝓝 (f x)) := by
      simpa only [Function.comp_apply, Pi.add_apply, add_sub_cancel_right] using hfa.sub hgu
    exact ⟨a,ha,hval,fun n => b n-grad (a n),hb.sub (hgrad.tendsto.comp ha),
      fun n => (vector_frechet_add_iff (hg (a n))).mp (hmem n)⟩
  · rintro ⟨a,ha,hfa,b,hb,hmem⟩
    have hgu := (hg x).continuousAt.tendsto.comp ha
    have hval : Tendsto (fun n => (f+g) (a n)) atTop (𝓝 ((f+g) x)) := hfa.add hgu
    have hv : Tendsto (fun n => b n+grad (a n)) atTop (𝓝 z) := by
      simpa only [sub_add_cancel] using! hb.add (hgrad.tendsto.comp ha)
    refine ⟨a,ha,hval,fun n => b n+grad (a n),hv,?_⟩
    intro n
    apply (vector_frechet_add_iff (hg (a n))).mpr
    simpa only [add_sub_cancel_right] using! hmem n
