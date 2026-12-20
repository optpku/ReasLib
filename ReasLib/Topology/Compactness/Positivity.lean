/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Compactness.Parameter
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Uniform positivity near a compact slice

If a continuous function `f : ℝ × X → ℝ` is strictly positive on
`{L} × K` for a compact set `K`, there is a single `δ > 0` such that
`f` stays strictly positive on `[L, L + δ] × K`. The interval can be
chosen with `L + δ < U` for any prescribed `U > L`.
-/

public section

open Filter Set
open scoped Topology

/-- A single positive constant bounds a continuous positive function and its
reciprocal on a compact set, even if the set is empty. -/
theorem IsCompact.exists_pos_mul_bounds {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, f x ≤ C ∧ 1 ≤ C * f x := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    (hf.sup (hf.inv₀ fun x hx ↦ (hpos x hx).ne'))).bddAbove
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have h : max (f x) (f x)⁻¹ ≤ max 1 C := le_trans (hC ⟨x, hx, rfl⟩) (le_max_right _ _)
  rw [← inv_le_iff_one_le_mul₀ (hpos x hx)]
  exact max_le_iff.mp h

/-- Choose one positive radius on a compact set from local statements
valid at all sufficiently small positive radii. This also covers the empty set. -/
theorem IsCompact.exists_pos_forall_of_eventually {X : Type*}
    [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {P : ℝ → X → Prop}
    (h : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioc 0 δ, P ε y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, P ε x := by
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < ε → P ε x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨δ, hδ, hd⟩ := h x hx
    filter_upwards [prod_mem_nhds (Iio_mem_nhds hδ) hd] with p hp
    exact fun he => hp.2 p.1 ⟨he, le_of_lt hp.1⟩
  suffices h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, P ε x by
    exact (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) h).exists
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with ε hε hP x hx
  exact hP x hx hε

/-- A continuous family that maps the initial compact slice into an open set
continues to do so on a common nontrivial closed interval. -/
theorem IsCompact.exists_pos_forall_mem_on_Icc {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K)
    {L U : ℝ} (hLU : L < U) {f : ℝ → X → Y} {W : Set Y} (hW : IsOpen W)
    (hf : ContinuousOn f.uncurry (Icc L U ×ˢ K)) (h : ∀ x ∈ K, f L x ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧
      ∀ t ∈ Icc L (L + δ), ∀ x ∈ K, f t x ∈ W := by
  have hu := hK.eventually_forall_mem_of_continuousWithinAt f W (S := Icc L U)
    (x₀ := L) (fun x hx => hW.mem_nhds (h x hx))
    (fun x hx => hf (L, x) ⟨⟨le_rfl, hLU.le⟩, hx⟩)
  rw [nhdsWithin_Icc_eq_nhdsGE hLU] at hu
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hLU)) hu)
  refine ⟨b - L, sub_pos.mpr hb, ?_⟩
  rw [add_sub_cancel]
  exact ⟨(hsub (right_mem_Icc.mpr hb.le)).1, fun _ ht => (hsub ht).2⟩

/-- If a jointly continuous real-valued function is strictly positive on `{L} × K`
for a compact set `K`, it remains strictly positive on `[L, L + δ] × K` for
some common radius `δ > 0` with `L + δ < U`, for every prescribed `U > L`. -/
theorem IsCompact.exists_pos_forall_pos_on_Icc {X : Type} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : ℝ × X → ℝ) (hf : Continuous f)
    (L U : ℝ) (hLU : L < U) (hpos : ∀ x ∈ K, 0 < f (L, x)) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧
      ∀ γ ∈ Icc L (L + δ), ∀ x ∈ K, 0 < f (γ, x) := by
  exact hK.exists_pos_forall_mem_on_Icc hLU (f := Function.curry f)
    (W := Ioi 0) isOpen_Ioi hf.continuousOn hpos
