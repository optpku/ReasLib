/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform norm-ball estimates along compact fibers

Product-neighborhood control along a compact fiber gives a common positive norm radius.
In particular, continuity along the fiber gives uniform control of value oscillation.
-/

public section

open Filter
open scoped Topology

universe u v w

namespace IsCompact

/-- Product-neighborhood control over a compact parameter set holds on one
positive norm ball in the increment variable. -/
lemma exists_pos_forall_of_eventually_nhds_zero {X : Type u} {Y : Type v}
    [SeminormedAddCommGroup X] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {P : X → Y → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : X × Y in 𝓝 (0, y), P z.1 z.2) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ → P h y := by
  -- First uniformize the neighborhood, then choose one metric ball inside it.
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hK.eventually_forall_of_forall_eventually hP)
  refine ⟨δ, hδ, ?_⟩
  intro y hy h hh
  exact hball (by simpa only [dist_zero_right] using hh) y hy

variable {Y : Type u} {X : Type v} {Z : Type w}
variable [NormedAddCommGroup Y]
variable [NormedAddCommGroup X]
variable [NormedAddCommGroup Z]

/-- A function continuous along a compact fiber varies uniformly little in
the second coordinate on one common norm ball. -/
lemma exists_pos_forall_norm_sub_lt {g : Y × X → Z} {x : X} {K : Set Y}
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContinuousAt g (y, x))
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ → ‖g (y, x + h) - g (y, x)‖ < c := by
  -- The difference of the shifted and base evaluations tends to zero at each fiber point.
  apply hK.exists_pos_forall_of_eventually_nhds_zero
  intro y hy
  let φ : X × Y → Y × X := fun z ↦ (z.2, x + z.1)
  let ψ : X × Y → Y × X := fun z ↦ (z.2, x)
  have hφ : Continuous φ :=
    continuous_snd.prodMk (continuous_const.add continuous_fst)
  have hψ : Continuous ψ := continuous_snd.prodMk continuous_const
  have hφy : Tendsto φ (𝓝 (0, y)) (𝓝 (y, x)) :=
    hφ.tendsto' (0, y) (y, x) (by simp only [φ, add_zero])
  have hψy : Tendsto ψ (𝓝 (0, y)) (𝓝 (y, x)) :=
    hψ.tendsto' (0, y) (y, x) (by simp only [ψ])
  have hshift : Tendsto (g ∘ φ) (𝓝 (0, y)) (𝓝 (g (y, x))) :=
    Filter.Tendsto.comp (hg y hy) hφy
  have hbase : Tendsto (g ∘ ψ) (𝓝 (0, y)) (𝓝 (g (y, x))) :=
    Filter.Tendsto.comp (hg y hy) hψy
  have hzero : Tendsto
      (fun z : X × Y ↦ ‖g (z.2, x + z.1) - g (z.2, x)‖)
      (𝓝 (0, y)) (𝓝 0) := by
    simpa only [φ, ψ, Function.comp_apply, sub_self, norm_zero] using
      (hshift.sub hbase).norm
  exact hzero.eventually (Iio_mem_nhds hc)

end IsCompact
