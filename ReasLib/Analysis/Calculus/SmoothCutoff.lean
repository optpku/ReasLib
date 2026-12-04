/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Calculus.ContDiff.SupportBounds

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth cutoffs on inner product spaces

A centered smooth bump takes values in `[0, 1]` and equals one on its
inner closed ball. Its function support is the outer open ball, and its
topological support is the outer closed ball. In finite dimensions that
support is compact and each fixed order of Fréchet derivative is globally
bounded.

A separate existence theorem gives a smooth scalar cutoff that equals one
on the topological support of a Euclidean vector field and vanishes
outside a prescribed open set containing that support.
-/

public section

noncomputable section

open Set
open scoped ContDiff

universe u

namespace SmoothCutoff

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth cutoff centered at `c`, equal to one on the inner closed ball and supported
in the outer ball. -/
noncomputable def centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) : E → ℝ :=
  (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c)

/-- The centered cutoff is infinitely differentiable. -/
theorem contDiff_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) : ContDiff ℝ ∞ (centeredBump c rIn rOut hrIn hr) := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).contDiff

/-- The centered cutoff equals one on its inner closed ball. -/
theorem centeredBump_eq_one_of_mem_closedBall (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) {x : E}
    (hx : x ∈ Metric.closedBall c rIn) : centeredBump c rIn rOut hrIn hr x = 1 := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).one_of_mem_closedBall hx

/-- The topological support of the centered cutoff is its outer closed ball. -/
theorem tsupport_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) :
    tsupport (centeredBump c rIn rOut hrIn hr) = Metric.closedBall c rOut := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).tsupport_eq

/-- The function support of the centered cutoff is its outer open ball. -/
theorem support_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) :
    Function.support (centeredBump c rIn rOut hrIn hr) = Metric.ball c rOut := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).support_eq

/-- The centered cutoff takes values in the unit interval. -/
theorem centeredBump_nonneg_le_one (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) (x : E) :
    0 ≤ centeredBump c rIn rOut hrIn hr x ∧ centeredBump c rIn rOut hrIn hr x ≤ 1 := by
  constructor
  · simpa only [centeredBump] using
      (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).nonneg' x
  · simpa only [centeredBump] using
      (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).le_one

/-- In finite-dimensional spaces the centered cutoff has compact support. -/
theorem hasCompactSupport_centeredBump [FiniteDimensional ℝ E] (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) :
    HasCompactSupport (centeredBump c rIn rOut hrIn hr) := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).hasCompactSupport

/-- Every fixed iterated derivative of a finite-dimensional centered cutoff has a global
nonnegative norm bound. -/
theorem exists_norm_iteratedFDeriv_centeredBump_le [FiniteDimensional ℝ E] (n : ℕ)
    (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedFDeriv ℝ n (centeredBump c rIn rOut hrIn hr) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_iteratedFDeriv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le (mod_cast le_top))

/-- The first derivative of a finite-dimensional centered cutoff has a global norm bound. -/
theorem exists_norm_fderiv_centeredBump_le [FiniteDimensional ℝ E] (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (centeredBump c rIn rOut hrIn hr) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_fderiv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le (mod_cast le_top))

/-- The second derivative of a finite-dimensional centered cutoff has a global norm bound. -/
theorem exists_norm_secondFDeriv_centeredBump_le [FiniteDimensional ℝ E] (c : E)
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖fderiv ℝ (fderiv ℝ (centeredBump c rIn rOut hrIn hr)) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_secondFDeriv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))

/-- A Euclidean vector field whose topological support is contained in an open set `Ω`
admits a smooth scalar cutoff valued in `[0, 1]` that equals `1` on its topological
support and vanishes pointwise outside `Ω`. -/
theorem exists_contDiff_one_on_tsupport {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsub : tsupport u ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ η ∧
      Set.EqOn η 1 (tsupport u) ∧
      (∀ x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))), η x = 0) ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) := by
  have hsClosed : IsClosed (tsupport u) := isClosed_tsupport u
  have hsInterior : tsupport u ⊆ interior (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr <| Ω.2.mem_nhds (hsub hx)
  rcases exists_contMDiffMap_one_nhds_of_subset_interior
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (n := (⊤ : ℕ∞)) hsClosed hsInterior with ⟨η, hη_one, hη_zero, hη_range⟩
  refine ⟨η.1, η.2.contDiff, ?_, hη_zero, hη_range⟩
  -- Equality on a neighborhood of the support restricts to equality on the support.
  intro x hx
  exact Filter.Eventually.self_of_nhdsSet hη_one x hx

end SmoothCutoff
