/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusJet
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform bounds for mixed cubic quotients

A jointly continuous scalar quotient has a uniform norm bound on the compact product
of the mixed-step parameter set and a closed interval of radii. The same bound applies
when the quotient agrees with a continuous kernel on the interior of that product.

For the mixed cubic denominator `θ.1 * r^3`, agreement with the kernel is needed only
where the denominator is nonzero. A quotient defined to be zero on the remaining
branches is still uniformly bounded.
-/

public section

open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- A quotient jointly continuous on the compact parameter tube of radius `δ` has a
positive uniform norm bound for parameters in `parameterSet β B` and radii `|r| < δ`. -/
theorem exists_quotient_norm_bound_of_continuousOn
    (β B δ : ℝ)
    (Q : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hQcont : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ Q z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-δ) δ)) :
    ∃ C > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C := by
  have hcompact : IsCompact (parameterSet β B ×ˢ Set.Icc (-δ) δ) :=
    (parameterSet_isCompact β B).prod isCompact_Icc
  have himage := hcompact.image_of_continuousOn hQcont
  obtain ⟨C, hC, hbound⟩ := himage.isBounded.exists_pos_norm_le
  refine ⟨C, hC, ?_⟩
  intro θ hθ r hr
  have hrIcc : r ∈ Set.Icc (-δ) δ :=
    ⟨le_of_lt (abs_lt.mp hr).1, le_of_lt (abs_lt.mp hr).2⟩
  exact hbound (Q θ r) ⟨(θ, r), ⟨hθ, hrIcc⟩, rfl⟩

/-- Joint continuity of a quotient on a compact parameter tube of some positive radius
yields a positive uniform norm bound on the strict interior of that tube. -/
theorem exists_local_quotient_norm_bound_of_continuousOn
    (β B : ℝ) (Q : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hQcont : ∃ δ > 0, ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ Q z.1 z.2)
      (parameterSet β B ×ˢ Set.Icc (-δ) δ)) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C := by
  obtain ⟨δ, hδ, hQcont⟩ := hQcont
  obtain ⟨C, hC, hbound⟩ :=
    exists_quotient_norm_bound_of_continuousOn β B δ Q hQcont
  exact ⟨C, hC, δ, hδ, hbound⟩

/-- A kernel jointly continuous on a compact parameter tube of positive radius yields a
positive uniform norm bound for a quotient that agrees with it throughout the strict
interior of that tube. -/
theorem exists_local_quotient_norm_bound_of_continuousKernel
    (β B : ℝ) (Q K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hcertificate : ∃ δ > 0,
      ContinuousOn
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
        (parameterSet β B ×ˢ Set.Icc (-δ) δ) ∧
      (∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → Q θ r = K θ r)) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ → ‖Q θ r‖ ≤ C := by
  obtain ⟨δ, hδ, hKcont, hQeq⟩ := hcertificate
  obtain ⟨C, hC, hKbound⟩ :=
    exists_quotient_norm_bound_of_continuousOn β B δ K hKcont
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro θ hθ r hr
  rw [hQeq θ hθ r hr]
  exact hKbound θ hθ r hr

/-- A quotient that is zero wherever the mixed cubic denominator vanishes has a positive
local uniform norm bound if it agrees with a jointly continuous kernel on the punctured
interior of a parameter tube of positive radius. The kernel is continuous on the closed
tube and may take arbitrary values on the zero branches. -/
theorem exists_local_quotient_norm_bound_of_punctured_kernel
    (β B : ℝ) (Q K : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (hcertificate : ∃ δ > 0,
      ContinuousOn
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ K z.1 z.2)
        (parameterSet β B ×ˢ Set.Icc (-δ) δ) ∧
      (∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        θ.1 * r ^ (3 : ℕ) ≠ 0 → Q θ r = K θ r))
    (hzero : ∀ θ r, θ.1 * r ^ (3 : ℕ) = 0 → Q θ r = 0) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖Q θ r‖ ≤ C := by
  obtain ⟨δ, hδ, hKcont, hQeq⟩ := hcertificate
  obtain ⟨C, hC, hKbound⟩ :=
    exists_quotient_norm_bound_of_continuousOn β B δ K hKcont
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro θ hθ r hr
  by_cases hden : θ.1 * r ^ (3 : ℕ) = 0
  · rw [hzero θ r hden]
    simpa only [norm_zero] using le_of_lt hC
  · rw [hQeq θ hθ r hr hden]
    exact hKbound θ hθ r hr

end DFP.TwoLeg.Mixed
