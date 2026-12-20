/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Basic.Real.Basic
public import ReasLib.Order.FiniteFamily

/-!
# A common initial scale for the DFP construction

A finite family of positive thresholds admits a single positive initial scale
below every threshold and at most `(2 * K)⁻¹`, where `K` is a positive Hessian
constant. This lets the construction impose all its smallness conditions at once.
-/

public section

universe u

/-- A finite family of positive real thresholds and a positive Hessian constant `K`
admit a common positive initial scale that is at most each threshold and at most
`(2 * K)⁻¹`. -/
theorem existsCommonInitialScale {ι : Type u} [Finite ι] (threshold : ι → ℝ) (K : ℝ)
    (h_threshold : ∀ i, 0 < threshold i) (hK : 0 < K) :
    ∃ ε₀ ∈ Set.Ioc 0 ((2 * K)⁻¹), ∀ i, ε₀ ≤ threshold i := by
  have hInvPos : 0 < (2 * K)⁻¹ := by
    exact inv_pos.mpr (mul_pos (by norm_num) hK)
  obtain ⟨ε₀, hε₀, hε₀Inv, hε₀Threshold⟩ :=
    Finite.exists_pos_le (2 * K)⁻¹ threshold hInvPos h_threshold
  exact ⟨ε₀, ⟨hε₀, hε₀Inv⟩, hε₀Threshold⟩
