/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Codex
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Lower semicontinuity of operator rank -/

public section

open Filter
open scoped Topology

universe u v w x

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {X : Type x} [TopologicalSpace X]

/-- Rank is lower semicontinuous in the operator norm. -/
theorem Filter.Tendsto.eventually_finrank_range_ge [FiniteDimensional 𝕜 E]
    {α : Type*} {l : Filter α} {A : α → E →L[𝕜] F} {B : E →L[𝕜] F}
    (hA : Tendsto A l (𝓝 B)) :
    ∀ᶠ y in l, Module.finrank 𝕜 B.range ≤ Module.finrank 𝕜 (A y).range := by
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := 𝕜) (E := E) (F := F)
    (Module.finrank 𝕜 B.range)
  have hmem : B ∈ {f : E →L[𝕜] F |
      (Module.finrank 𝕜 B.range : Cardinal) ≤ (f : E →ₗ[𝕜] F).rank} := by
    change (Module.finrank 𝕜 B.range : Cardinal) ≤ Module.rank 𝕜 B.range
    rw [Module.finrank_eq_rank']
  have hev := hA.eventually (hopen.mem_nhds hmem)
  filter_upwards [hev] with y hy
  change (Module.finrank 𝕜 B.range : Cardinal) ≤ Module.rank 𝕜 (A y).range at hy
  rw [← Module.finrank_eq_rank'] at hy
  exact_mod_cast hy

theorem ContinuousWithinAt.eventually_finrank_range_ge
    [FiniteDimensional 𝕜 E]
    {A : X → E →L[𝕜] F} {s : Set X} {x : X}
    (hA : ContinuousWithinAt A s x) :
    ∀ᶠ y in 𝓝[s] x,
      Module.finrank 𝕜 (A x).range ≤ Module.finrank 𝕜 (A y).range := by
  exact hA.tendsto.eventually_finrank_range_ge

theorem ContinuousAt.eventually_finrank_range_ge
    [FiniteDimensional 𝕜 E]
    {A : X → E →L[𝕜] F} {x : X} (hA : ContinuousAt A x) :
    ∀ᶠ y in 𝓝 x,
      Module.finrank 𝕜 (A x).range ≤ Module.finrank 𝕜 (A y).range := by
  exact hA.tendsto.eventually_finrank_range_ge

protected theorem ContinuousLinearMap.Internal.finrank_eq_real_dual
    (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
  Subspace.dual_finrank_eq.symm.trans LinearMap.toContinuousLinearMap.finrank_eq

protected theorem ContinuousLinearMap.Internal.isOpen_surjective_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Function.Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hL
  have hLR : L.comp R = ContinuousLinearMap.id ℝ F := by
    ext x
    exact hR x
  have hnh : Set.range (fun A : F ≃L[ℝ] F => (A : F →L[ℝ] F)) ∈ 𝓝 (L.comp R) := by
    rw [hLR]
    exact (ContinuousLinearEquiv.refl ℝ F).nhds
  have hc : Continuous (fun S : E →L[ℝ] F => S.comp R) :=
    continuous_id.clm_comp continuous_const
  apply Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds hnh)
  rintro S ⟨A, hA⟩
  change (A : F →L[ℝ] F) = S.comp R at hA
  have hs : Function.Surjective (S.comp R) := by
    rw [← hA]
    exact A.surjective
  exact Function.Surjective.of_comp hs

end
