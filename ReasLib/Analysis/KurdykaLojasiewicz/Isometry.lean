/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Isometric invariance of the Kurdyka–Łojasiewicz property

A real linear isometric equivalence transports Fréchet and limiting
subgradients and preserves the extended distance from zero to the limiting
subdifferential. These identities allow the local Kurdyka–Łojasiewicz
inequality to be pulled back with the same desingularizer. Applying the
result in both directions gives invariance of the KL property.
-/

public section

open Filter
open scoped Topology RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A real linear isometric equivalence sends
Fréchet subgradients of a pullback to Fréchet subgradients of the original function. -/
private lemma Subdifferential.mapMemFrechet (e : E ≃ₗᵢ[ℝ] F) {σ : F → EReal} {x v : E}
    (hv : v ∈ frechet (σ ∘ e) x) : e v ∈ frechet σ (e x) := by
  -- Map the eventual lower support, preserving both the inner product and norm.
  obtain ⟨hbot, htop, hsupport⟩ := mem_frechet_iff.mp hv
  refine mem_frechet_iff.mpr ⟨hbot, htop, fun ε hε ↦ ?_⟩
  have hmap : Filter.map e (𝓝 x) = 𝓝 (e x) := e.toHomeomorph.map_nhds_eq x
  rw [← hmap, Filter.eventually_map]
  simpa only [← e.map_sub, e.inner_map_map, e.norm_map, Function.comp_apply] using hsupport ε hε

/-- A real linear isometric equivalence sends
limiting subgradients of a pullback to limiting subgradients of the original function. -/
private lemma Subdifferential.mapMemLimiting (e : E ≃ₗᵢ[ℝ] F) {σ : F → EReal} {x v : E}
    (hv : v ∈ limiting (σ ∘ e) x) : e v ∈ limiting σ (e x) := by
  -- Apply the isometry to the two vector sequences; the values do not change.
  obtain ⟨points, subgradients, hfr, hx, hσ, hv⟩ := mem_limiting_iff.mp hv
  exact mem_limiting_iff.mpr ⟨e ∘ points, e ∘ subgradients, fun k ↦ mapMemFrechet e (hfr k),
    e.continuousAt.tendsto.comp hx, hσ, e.continuousAt.tendsto.comp hv⟩

/-- A vector is a Fréchet subgradient of an extended-real pullback along a real linear isometric
equivalence exactly when its image is a Fréchet subgradient at the image point. -/
lemma Subdifferential.mem_frechet_comp_linearIsometryEquiv_iff
    (e : E ≃ₗᵢ[ℝ] F) {σ : F → EReal} {x v : E} :
    v ∈ frechet (σ ∘ e) x ↔ e v ∈ frechet σ (e x) := by
  refine ⟨mapMemFrechet e, fun hv ↦ ?_⟩
  have hcomp : (σ ∘ e) ∘ e.symm = σ := by
    funext y
    simp only [Function.comp_apply, e.apply_symm_apply]
  have hv' : e v ∈ frechet ((σ ∘ e) ∘ e.symm) (e x) := by rwa [hcomp]
  simpa only [e.symm_apply_apply] using mapMemFrechet e.symm hv'

/-- A vector is a limiting subgradient of an extended-real pullback along a real linear isometric
equivalence exactly when its image is a limiting subgradient at the image point. -/
lemma Subdifferential.mem_limiting_comp_linearIsometryEquiv_iff
    (e : E ≃ₗᵢ[ℝ] F) {σ : F → EReal} {x v : E} :
    v ∈ limiting (σ ∘ e) x ↔ e v ∈ limiting σ (e x) := by
  refine ⟨mapMemLimiting e, fun hv ↦ ?_⟩
  have hcomp : (σ ∘ e) ∘ e.symm = σ := by
    funext y
    simp only [Function.comp_apply, e.apply_symm_apply]
  have hv' : e v ∈ limiting ((σ ∘ e) ∘ e.symm) (e x) := by rwa [hcomp]
  simpa only [e.symm_apply_apply] using mapMemLimiting e.symm hv'

/-- The limiting subdifferential of a pullback
maps onto the limiting subdifferential of the original function. -/
private lemma Subdifferential.imageLimitingComp (e : E ≃ₗᵢ[ℝ] F) (σ : F → EReal) (x : E) :
    e '' limiting (σ ∘ e) x = limiting σ (e x) := by
  -- Forward inclusion uses the transported sequences; the inverse gives surjectivity.
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mapMemLimiting e hw
  · intro hv
    have hcomp : (σ ∘ e) ∘ e.symm = σ := by
      funext y
      simp only [Function.comp_apply, e.apply_symm_apply]
    have hv' : v ∈ limiting ((σ ∘ e) ∘ e.symm) (e x) := by rwa [hcomp]
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    simpa only [e.symm_apply_apply] using mapMemLimiting e.symm hv'

/-- The extended distance from zero to the limiting
subdifferential is invariant under a real linear isometric equivalence. -/
private lemma Subdifferential.infEDistLimitingComp (e : E ≃ₗᵢ[ℝ] F) (σ : F → EReal) (x : E) :
    Metric.infEDist 0 (limiting (σ ∘ e) x) = Metric.infEDist 0 (limiting σ (e x)) := by
  -- Use the image formula for extended distance, including for empty sets.
  simpa only [imageLimitingComp, e.map_zero] using
    (Metric.infEDist_image (x := (0 : E)) (t := limiting (σ ∘ e) x) e.isometry).symm

/-- Pulling back under a real linear isometry
preserves the pointwise KL inequality with the same desingularizer. -/
lemma KurdykaLojasiewicz.AtWith.compLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    {σ : F → EReal} {x : E} {φ : ℝ → ℝ} (h : AtWith σ (e x) φ) :
    AtWith (σ ∘ e) x φ := by
  -- Pull back the neighborhood and leave the level window and desingularizer unchanged.
  obtain ⟨hbot, htop, η, U, hη, hU, hφ, hineq⟩ := h
  refine ⟨hbot, htop, η, e ⁻¹' U, hη, e.continuousAt.preimage_mem_nhds hU, hφ, ?_⟩
  intro y hy hybot hytop s hs hsη
  rw [Subdifferential.infEDistLimitingComp]
  exact hineq (e y) hy hybot hytop hs hsη

/-- Pulling back under a real linear isometric
equivalence preserves the KL property. -/
private lemma KurdykaLojasiewicz.IsKL.compLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    {σ : F → WithTop ℝ} (hσ : IsKL σ) : IsKL (σ ∘ e) := by
  -- Map a guarded subgradient to obtain a point at which the KL hypothesis applies.
  intro x hx
  obtain ⟨v, hv⟩ := hx
  obtain ⟨hfinite, hv⟩ := Subdifferential.mem_limitingOnDomain_iff.mp hv
  obtain ⟨φ, hφ⟩ := hσ (e x) ⟨e v, Subdifferential.mem_limitingOnDomain_iff.mpr
    ⟨hfinite, Subdifferential.mapMemLimiting e hv⟩⟩
  exact ⟨φ, hφ.compLinearIsometryEquiv e⟩

/-- The KL property is invariant under
precomposition by a real linear isometric equivalence. -/
lemma KurdykaLojasiewicz.isKL_comp_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F)
    (σ : F → WithTop ℝ) : IsKL (σ ∘ e) ↔ IsKL σ := by
  -- The reverse isometry recovers the original function from the pullback.
  refine ⟨fun h ↦ ?_, fun h ↦ h.compLinearIsometryEquiv e⟩
  simpa only [Function.comp_def, e.apply_symm_apply] using h.compLinearIsometryEquiv e.symm
