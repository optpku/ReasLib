/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Topology.Connected
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {γ γ' : ℝ → M} {v : (x : M) → TangentSpace I x} {K : Set ℝ} {t₀ : ℝ}

theorem isMIntegralCurveOn_eqOn_of_contMDiff
    (hK : IsOpen K) (hconn : IsPreconnected K) (ht₀ : t₀ ∈ K)
    (hinterior : ∀ t ∈ K, I.IsInteriorPoint (γ t))
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v K) (hγ' : IsMIntegralCurveOn γ' v K)
    (h : γ t₀ = γ' t₀) : EqOn γ γ' K := by
  refine hconn.eqOn_of_eventuallyEq (fun _ ht => hγ.continuousWithinAt ht)
    (fun _ ht => hγ'.continuousWithinAt ht) ht₀ h ?_
  intro t ht he
  have hmem := hK.mem_nhds ht
  exact (isMIntegralCurveAt_eventuallyEq_of_contMDiffAt (hinterior t ht) hv.contMDiffAt
    (hγ.isMIntegralCurveAt hmem) (hγ'.isMIntegralCurveAt hmem) he).filter_mono nhdsWithin_le_nhds

theorem isMIntegralCurveOn_eqOn_of_contMDiff_boundaryless [BoundarylessManifold I M]
    (hK : IsOpen K) (hconn : IsPreconnected K) (ht₀ : t₀ ∈ K)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v K) (hγ' : IsMIntegralCurveOn γ' v K)
    (h : γ t₀ = γ' t₀) : EqOn γ γ' K :=
  isMIntegralCurveOn_eqOn_of_contMDiff hK hconn ht₀
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hv hγ hγ' h
