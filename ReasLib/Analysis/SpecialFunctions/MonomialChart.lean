/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi

/-!
# Monomial substitutions on the unit cube

A `MonomialCubeChart` is a continuous self-map of the closed unit cube with an
injective, monotone linear map on exponent vectors. Substituting the chart into a
monomial with nonnegative real exponents gives the monomial with the pulled-back
exponent vector.

The identity and composition give charts, with the exponent maps composing in
reverse order. Finite covers by charts remain covers when each chart is refined
by a cover of its parameter cube.
-/

@[expose] public section

/-- A continuous self-map of the closed unit cube with an
injective, order-preserving linear pullback on monomial exponents. -/
structure MonomialCubeChart (ι : Type*) [Fintype ι] where
  param : (ι → ℝ) → (ι → ℝ)
  pullback : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
  continuous_param : Continuous param
  mapsTo_cube : Set.MapsTo param (Set.Icc 0 1) (Set.Icc 0 1)
  monotone_pullback : Monotone pullback
  injective_pullback : Function.Injective pullback
  monomial : ∀ {x e}, x ∈ Set.Icc 0 1 → 0 ≤ e →
    (∏ k, param x k ^ e k) = ∏ k, x k ^ pullback e k

namespace MonomialCubeChart

/-- The identity chart leaves the cube and exponents unchanged. -/
def id {ι : Type*} [Fintype ι] : MonomialCubeChart ι := {
  param := _root_.id
  pullback := LinearMap.id
  continuous_param := continuous_id
  mapsTo_cube := fun _ hx ↦ hx
  monotone_pullback := fun _ _ h ↦ h
  injective_pullback := fun _ _ h ↦ h
  monomial := fun _ _ ↦ rfl
}

/-- Substitution preserves nonnegative exponents. -/
lemma pullback_nonneg {ι : Type*} [Fintype ι] (chart : MonomialCubeChart ι)
    {e : ι → ℝ} (he : 0 ≤ e) : 0 ≤ chart.pullback e := by
  -- Monotonicity compares with the zero exponent vector.
  simpa only [map_zero] using chart.monotone_pullback he

/-- In a composite, monomial exponents pull back in reverse order. -/
lemma monomial_comp {ι : Type*} [Fintype ι] (outer inner : MonomialCubeChart ι)
    {x e : ι → ℝ} (hx : x ∈ Set.Icc 0 1) (he : 0 ≤ e) :
    (∏ k, outer.param (inner.param x) k ^ e k) =
      ∏ k, x k ^ inner.pullback (outer.pullback e) k := by
  -- The intermediate point and exponent stay in the required domains.
  rw [outer.monomial (inner.mapsTo_cube hx) he, inner.monomial hx (outer.pullback_nonneg he)]

/-- Compose two substitutions on the same cube. -/
def comp {ι : Type*} [Fintype ι] (outer inner : MonomialCubeChart ι) : MonomialCubeChart ι := {
  param := outer.param ∘ inner.param
  pullback := inner.pullback.comp outer.pullback
  continuous_param := outer.continuous_param.comp inner.continuous_param
  mapsTo_cube := outer.mapsTo_cube.comp inner.mapsTo_cube
  monotone_pullback := inner.monotone_pullback.comp outer.monotone_pullback
  injective_pullback := inner.injective_pullback.comp outer.injective_pullback
  monomial := outer.monomial_comp inner
}

/-- A family covers the cube if each point has a preimage
in the cube under a member of the family. -/
def Covers {ι : Type*} [Fintype ι] (charts : Finset (MonomialCubeChart ι)) : Prop :=
  ∀ x ∈ Set.Icc 0 1, ∃ c ∈ charts, ∃ y ∈ Set.Icc 0 1, c.param y = x

/-- The union of composites with a cover in each parameter
cube is again a cover, including the closed faces. -/
lemma covers_comp {ι : Type*} [Fintype ι] [DecidableEq (MonomialCubeChart ι)]
    {charts : Finset (MonomialCubeChart ι)} (hCharts : Covers charts)
    {next : MonomialCubeChart ι → Finset (MonomialCubeChart ι)}
    (hNext : ∀ c ∈ charts, Covers (next c)) :
    Covers (charts.biUnion fun c ↦ (next c).image (c.comp)) := by
  -- Lift first to a chart and then to its refinement.
  intro x hx
  obtain ⟨c, hc, y, hy, rfl⟩ := hCharts x hx
  obtain ⟨d, hd, z, hz, rfl⟩ := hNext c hc y hy
  exact ⟨c.comp d, Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ hd⟩, z, hz, rfl⟩

end MonomialCubeChart
