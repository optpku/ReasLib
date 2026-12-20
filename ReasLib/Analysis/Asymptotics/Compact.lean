/-
Copyright (c) 2024 Lawrence Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lawrence Wu
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform estimates from compactness

The parameter may vary along any filter, including one factor of a product.
The only condition is eventual membership in a fixed compact set.
-/

public section

open Asymptotics Filter

variable {ι X E : Type*} [TopologicalSpace X] {K : Set X}
  {l : Filter ι} {a : ι → X} {f : X → E}

/-- A continuous function of a parameter in a compact set is bounded. -/
theorem ContinuousOn.isBigO_one_of_eventually_mem [SeminormedAddCommGroup E]
    (hf : ContinuousOn f K) (hK : IsCompact K) (ha : ∀ᶠ i in l, a i ∈ K) :
    (fun i ↦ f (a i)) =O[l] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  rw [isBigO_one_iff]
  exact ⟨C, eventually_map.mpr (ha.mono fun i hi ↦ hC _ hi)⟩

/-- A nonvanishing continuous function of the same parameter is also
bounded away from zero. -/
theorem ContinuousOn.isTheta_one_of_eventually_mem [NormedAddCommGroup E]
    (hf : ContinuousOn f K) (hK : IsCompact K) (ha : ∀ᶠ i in l, a i ∈ K)
    (hn : ∀ x ∈ K, f x ≠ 0) :
    (fun i ↦ f (a i)) =Θ[l] fun _ ↦ (1 : ℝ) := by
  refine ⟨hf.isBigO_one_of_eventually_mem hK ha, ?_⟩
  have hp (x : X) (hx : x ∈ K) := norm_ne_zero_iff.mpr (hn x hx)
  have hi := (hf.norm.inv₀ hp).isBigO_one_of_eventually_mem hK ha
  have hnz : ∀ᶠ i in l, ‖f (a i)‖⁻¹ = 0 → (1 : ℝ) = 0 :=
    ha.mono fun _ h h₀ ↦ (inv_ne_zero (hp _ h) h₀).elim
  simpa only [Pi.inv_apply, inv_inv, inv_one, isBigO_norm_right] using hi.inv_rev hnz

open Bornology in
/-- A tail bound and continuity give one bound on the whole space. -/
theorem Continuous.exists_nonneg_bound_of_eventually_le [SeminormedAddCommGroup E]
    (hf : Continuous f) {C : ℝ} (ht : ∀ᶠ x in cocompact X, ‖f x‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨K, hk, h⟩ := mem_cocompact.mp ht
  obtain ⟨D, hd⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 (max C D), le_max_left .., fun x ↦ le_trans ?_ (le_max_right ..)⟩
  by_cases hx : x ∈ K
  · exact (hd x hx).trans (le_max_right ..)
  exact (show ‖f x‖ ≤ C from h hx).trans (le_max_left ..)
