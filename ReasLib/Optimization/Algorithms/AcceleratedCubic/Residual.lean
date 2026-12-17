/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A dual pairing from the cubic residual

The parameter ρ can be the step norm itself or any larger trial radius.
The zero-radius branch requires no division by a positive lower bound.
-/

public section

namespace AcceleratedCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound for the pairing of the new gradient and the negative step. -/
theorem pairing {M L ρ : ℝ} {d g : E} (hM : 0 < M) (hr : ‖d‖ ≤ ρ)
    (h : ‖g + (M / 2 * ‖d‖) • d‖ ≤ L / 2 * ‖d‖ ^ 2) :
    1 / (M * ρ) * ‖g‖ ^ 2 + (M ^ 2 - L ^ 2) / (4 * M) * ‖d‖ ^ 3 ≤
      inner ℝ g (-d) := by
  by_cases hd : d = 0
  · have hg : g = 0 := by simpa [hd] using h
    simp [hg, hd]
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hρ := hd'.trans_le hr
  have hb := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ M / 2 * ‖d‖ by positivity)] at hb
  calc
    _ ≤ 1 / (M * ‖d‖) * ‖g‖ ^ 2 + (M ^ 2 - L ^ 2) / (4 * M) * ‖d‖ ^ 3 := by
      gcongr
    _ ≤ inner ℝ g (-d) := by
      rw [inner_neg_right]
      field_simp
      linarith only [hb]

/-- The normalization M ≥ L/σ gives the correction used by the algorithm. -/
theorem pairing_of_ratio {M L σ ρ : ℝ} {d g : E}
    (hM : 0 < M) (hL : 0 ≤ L) (hσ : L ≤ σ * M)
    (hr : ‖d‖ ≤ ρ) (h : ‖g + (M / 2 * ‖d‖) • d‖ ≤ L / 2 * ‖d‖ ^ 2) :
    1 / (M * ρ) * ‖g‖ ^ 2 + (1 - σ ^ 2) / 4 * M * ‖d‖ ^ 3 ≤
      inner ℝ g (-d) := by
  apply le_trans _ (pairing hM hr h)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hL hσ 2]

end AcceleratedCubic
