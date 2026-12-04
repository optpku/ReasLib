/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Normalization onto the unit sphere

Scaling a nonzero vector by the reciprocal of its norm places it on the unit
sphere. Normalizing a continuous nonvanishing map gives a continuous map into
that sphere. Normalization also carries convergence to a nonzero vector to
convergence to its normalization.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 2, for
  normalization into the sphere.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 7, for convergence under normalization.
-/

@[expose] public section

open scoped ContinuousMap

noncomputable section

/-- The normalization of a nonzero vector lies on the unit sphere. -/
lemma NormedSpace.normalize_mem_unitSphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
  -- Turn the goal into the norm-one characterization of the unit sphere.
  simpa [mem_sphere_zero_iff_norm] using NormedSpace.norm_normalize hv

/-- Package a nonzero vector as the corresponding point on the unit
sphere obtained by normalization. -/
def NormedSpace.normalizeToSphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (hv : v ≠ 0) : Metric.sphere (0 : V) 1 :=
  ⟨NormedSpace.normalize v, NormedSpace.normalize_mem_unitSphere hv⟩

/-- The normalized nonzero-vector construction is continuous. -/
lemma NormedSpace.continuous_normalizeToSphere {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : C(X, V)) (hf : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ NormedSpace.normalizeToSphere (f x) (hf x) := by
  -- Continuity comes from the explicit formula `normalize x = ‖x‖⁻¹ • x`.
  apply Continuous.subtype_mk
  change Continuous fun x ↦ (‖f x‖⁻¹ : ℝ) • f x
  exact
    ((continuous_norm.comp f.continuous).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hf x)).smul
      f.continuous

/-- Normalize a continuous nonvanishing vector field into the unit
sphere. -/
def ContinuousMap.normalizeToSphere {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : C(X, V)) (hf : ∀ x, f x ≠ 0) :
    C(X, Metric.sphere (0 : V) 1) where
  toFun x := NormedSpace.normalizeToSphere (f x) (hf x)
  continuous_toFun := NormedSpace.continuous_normalizeToSphere f hf

/-- A family of vectors converging to a nonzero vector in a real normed space
converges after normalization to the normalization of its limit. -/
theorem Filter.Tendsto.normalize_of_ne_zero
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Filter α} {u : α → V} {v : V}
    (hu : Filter.Tendsto u F (nhds v)) (hv : v ≠ 0) :
    Filter.Tendsto (fun x ↦ NormedSpace.normalize (u x)) F (nhds (NormedSpace.normalize v)) := by
  have hInv : Filter.Tendsto (fun x ↦ ‖u x‖⁻¹) F (nhds ‖v‖⁻¹) :=
    hu.norm.inv₀ (norm_ne_zero_iff.mpr hv)
  exact hInv.smul hu

