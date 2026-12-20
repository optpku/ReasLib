/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Holomorphic compatibility of complex charts

The analytic structure groupoid on `ℂ` defines when two complex charts are
holomorphically compatible. Pairwise compatibility of the charts in an atlas
characterizes the analytic manifold structure, and compatibility with the chosen
atlas characterizes membership in its maximal atlas.

Open restrictions of a chart are compatible with the original chart. Compatibility
between all pairs of charts from two complex atlases defines an equivalence relation.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Chapter 1.
-/

@[expose] public section

open Set
open scoped ContDiff Manifold

universe u

noncomputable section

/-- The canonical analytic structure groupoid on the complex numbers. -/
abbrev biholomorphicGroupoid : StructureGroupoid ℂ :=
  contDiffGroupoid ω 𝓘(ℂ)

variable {X : Type u} [TopologicalSpace X]

/-- Two complex charts are holomorphically compatible when their transition map belongs to the
canonical analytic groupoid on ℂ. -/
def holomorphicallyCompatible (e e' : OpenPartialHomeomorph X ℂ) : Prop :=
  e.symm ≫ₕ e' ∈ biholomorphicGroupoid

/-- Holomorphic compatibility of complex charts is symmetric. -/
theorem holomorphicallyCompatible_symm {e e' : OpenPartialHomeomorph X ℂ} :
    holomorphicallyCompatible e e' ↔ holomorphicallyCompatible e' e := by
  unfold holomorphicallyCompatible
  constructor <;> intro h <;>
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using biholomorphicGroupoid.symm h

section ChartedSpace

variable [ChartedSpace ℂ X]

/-- A complex chart lies in the biholomorphic maximal atlas exactly when it is holomorphically
compatible, in both directions, with every chart of the chosen atlas. -/
theorem memBiholomorphicMaximalAtlas_iff {e : OpenPartialHomeomorph X ℂ} :
    e ∈ biholomorphicGroupoid.maximalAtlas X ↔
      ∀ e' ∈ atlas ℂ X, holomorphicallyCompatible e e' ∧ holomorphicallyCompatible e' e :=
  Iff.rfl

/-- A complex charted space has the canonical groupoid exactly when every pair of atlas charts is
holomorphically compatible. -/
theorem hasGroupoid_iff_holomorphicallyCompatible :
    HasGroupoid X biholomorphicGroupoid ↔
      ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
        e ∈ atlas ℂ X → e' ∈ atlas ℂ X → holomorphicallyCompatible e e' := by
  constructor
  · intro h e e' he he'
    exact h.compatible he he'
  · intro h
    exact ⟨fun he he' ↦ h he he'⟩

/-- The canonical analytic manifold structure follows from a canonical groupoid structure on a
complex charted space. -/
instance instIsManifoldOfHasGroupoid [HasGroupoid X biholomorphicGroupoid] :
    IsManifold 𝓘(ℂ) ω X :=
  IsManifold.mk' 𝓘(ℂ) ω X

/-- A complex charted space is an analytic manifold exactly when every pair of atlas charts is
holomorphically compatible. -/
theorem isManifold_iff_holomorphicallyCompatible :
    IsManifold 𝓘(ℂ) ω X ↔
      ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
        e ∈ atlas ℂ X → e' ∈ atlas ℂ X → holomorphicallyCompatible e e' := by
  constructor
  · intro h
    exact hasGroupoid_iff_holomorphicallyCompatible.mp h.toHasGroupoid
  · intro h
    exact IsManifold.mk' 𝓘(ℂ) ω X
      (gr := hasGroupoid_iff_holomorphicallyCompatible.mpr h)

/-- Holomorphic compatibility of all atlas charts gives the corresponding canonical groupoid
structure. -/
theorem hasGroupoid_of_holomorphicallyCompatible
    (hcompat :
      ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
        e ∈ atlas ℂ X → e' ∈ atlas ℂ X → holomorphicallyCompatible e e') :
    HasGroupoid X biholomorphicGroupoid :=
  (hasGroupoid_iff_holomorphicallyCompatible).2 hcompat

/-- Holomorphic compatibility of all atlas charts gives the canonical analytic manifold structure. -/
theorem isManifold_of_holomorphicallyCompatible
    (hcompat :
      ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
        e ∈ atlas ℂ X → e' ∈ atlas ℂ X → holomorphicallyCompatible e e') :
    IsManifold 𝓘(ℂ) ω X :=
  (isManifold_iff_holomorphicallyCompatible).2 hcompat

end ChartedSpace

/-- Two complex atlases are analytically equivalent when every chart of the first is
holomorphically compatible with every chart of the second. -/
def analyticallyEquivalent (c c' : ChartedSpace ℂ X) : Prop :=
  ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
    e ∈ c.atlas → e' ∈ c'.atlas → holomorphicallyCompatible e e'

/-- Analytic equivalence of complex atlases is symmetric. -/
theorem analyticallyEquivalent_symm [ChartedSpace ℂ X] {c c' : ChartedSpace ℂ X} :
    analyticallyEquivalent c c' ↔ analyticallyEquivalent c' c := by
  constructor <;> intro h e e' he he' <;>
    exact holomorphicallyCompatible_symm.mp (h he' he)


/-- Restricting a complex chart to the intersection of its source with an open set gives a chart
holomorphically compatible with the original chart. -/
theorem holomorphicallyCompatible_restrOpen (e : OpenPartialHomeomorph X ℂ) {s : Set X}
    (hs : IsOpen s) :
    holomorphicallyCompatible (e.restrOpen s hs) e := by
  apply holomorphicallyCompatible_symm.mpr
  change e.symm.trans (e.restrOpen s hs) ∈ biholomorphicGroupoid
  have hrestr : e.restrOpen s hs = (OpenPartialHomeomorph.ofSet s hs).trans e := by
    rw [OpenPartialHomeomorph.ofSet_trans]
    apply OpenPartialHomeomorph.toPartialEquiv_injective
    exact (e.restrOpen_toPartialEquiv s hs).trans (e.restr_toPartialEquiv' s hs).symm
  rw [hrestr, ← OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.trans_ofSet,
    OpenPartialHomeomorph.restr_trans]
  simpa only [interior_interior, OpenPartialHomeomorph.restr] using
    closedUnderRestriction' (G := biholomorphicGroupoid) (symm_trans_mem_contDiffGroupoid e)
      (s := interior (e.symm ⁻¹' s)) isOpen_interior

namespace ChartedSpace

/-- A chosen charted-space structure on `X` is a complex atlas when its charts are pairwise
holomorphically compatible. -/
def IsComplexAtlas (c : ChartedSpace ℂ X) : Prop :=
  ∀ ⦃e e' : OpenPartialHomeomorph X ℂ⦄,
    e ∈ c.atlas → e' ∈ c.atlas → holomorphicallyCompatible e e'

/-- A chosen charted-space structure is a complex atlas exactly when it is analytically equivalent
to itself. -/
theorem isComplexAtlas_iff_analyticallyEquivalent_self (c : ChartedSpace ℂ X) :
    c.IsComplexAtlas ↔ analyticallyEquivalent c c :=
  Iff.rfl

end ChartedSpace

/-- Analytic equivalence of complex atlases is reflexive. -/
theorem analyticallyEquivalent_refl {c : ChartedSpace ℂ X} (hc : c.IsComplexAtlas) :
    analyticallyEquivalent c c :=
  hc

/-- Analytic equivalence of chosen charted-space structures is transitive. -/
theorem analyticallyEquivalent_trans {c₁ c₂ c₃ : ChartedSpace ℂ X}
    (h₁₂ : analyticallyEquivalent c₁ c₂) (h₂₃ : analyticallyEquivalent c₂ c₃) :
    analyticallyEquivalent c₁ c₃ := by
  intro e e' he he'
  exact @StructureGroupoid.compatible_of_mem_maximalAtlas ℂ X _ _ c₂ biholomorphicGroupoid e e'
    (by
      intro f hf
      exact ⟨h₁₂ he hf, (holomorphicallyCompatible_symm).1 (h₁₂ he hf)⟩)
    (by
      intro f hf
      exact ⟨(holomorphicallyCompatible_symm).1 (h₂₃ hf he'), h₂₃ hf he'⟩)

/-- Analytic equivalence of complex atlases is an equivalence relation. -/
theorem analyticallyEquivalent_equivalence :
    Equivalence
      (fun c c' : { c : ChartedSpace ℂ X // c.IsComplexAtlas } ↦
        analyticallyEquivalent c.1 c'.1) where
  refl c := analyticallyEquivalent_refl c.2
  symm := by
    intro _ _ h e e' he he'
    exact (holomorphicallyCompatible_symm).1 (h he' he)
  trans h₁₂ h₂₃ := analyticallyEquivalent_trans h₁₂ h₂₃

/-- Analytic equivalence equips complex atlases on `X` with their canonical equivalence relation. -/
instance analyticallyEquivalentSetoid :
    Setoid { c : ChartedSpace ℂ X // c.IsComplexAtlas } where
  r c c' := analyticallyEquivalent c.1 c'.1
  iseqv := analyticallyEquivalent_equivalence

end
