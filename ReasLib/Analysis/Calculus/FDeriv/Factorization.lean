/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Cubic norm bounds for factored Fréchet derivatives

For a map on a product with a real first coordinate, a derivative of the form
`ε ^ 3 • A (ε, z)` has norm at most `C * |ε| ^ 3` wherever the coefficient has
norm at most `C`. If the factorization holds near a point and the coefficient is
continuous there, a single positive constant gives this bound near that point.
-/

public section

open Filter
open scoped Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the real Fréchet derivative at `(ε, z)` is `ε ^ 3` times a coefficient of norm
at most `C`, its norm is at most `C * |ε| ^ 3`. -/
theorem norm_fderiv_le_of_cube_smul
    {g : ℝ × E → F} {A : ℝ × E → (ℝ × E) →L[ℝ] F}
    {ε : ℝ} {z : E} {C : ℝ}
    (hfactor : fderiv ℝ g (ε, z) = ε ^ 3 • A (ε, z))
    (hA : ‖A (ε, z)‖ ≤ C) :
    ‖fderiv ℝ g (ε, z)‖ ≤ C * |ε| ^ (3 : ℕ) := by
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_pow]
  have hpow_nonneg : 0 ≤ |ε| ^ (3 : ℕ) := pow_nonneg (abs_nonneg ε) 3
  calc
    |ε| ^ (3 : ℕ) * ‖A (ε, z)‖ ≤ |ε| ^ (3 : ℕ) * C :=
      mul_le_mul_of_nonneg_left hA hpow_nonneg
    _ = C * |ε| ^ (3 : ℕ) := mul_comm _ _

/-- If the real Fréchet derivative eventually factors as the cube of the first coordinate
times a coefficient continuous at `x₀`, its norm is eventually at most a positive constant
times the cube of the absolute value of that coordinate. -/
theorem eventually_norm_fderiv_le_of_cube_smul
    {g : ℝ × E → F} {A : ℝ × E → (ℝ × E) →L[ℝ] F}
    {x₀ : ℝ × E}
    (hfactor : ∀ᶠ x in 𝓝 x₀, fderiv ℝ g x = x.1 ^ 3 • A x)
    (hA : ContinuousAt A x₀) :
    ∃ C > 0, ∀ᶠ x in 𝓝 x₀,
      ‖fderiv ℝ g x‖ ≤ C * |x.1| ^ (3 : ℕ) := by
  let C : ℝ := ‖A x₀‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hAnorm : Tendsto (fun x : ℝ × E ↦ ‖A x‖) (𝓝 x₀) (𝓝 ‖A x₀‖) :=
    hA.norm
  have hAevent : ∀ᶠ x in 𝓝 x₀, ‖A x‖ < C := by
    have hIio : ‖A x₀‖ < C := lt_add_of_pos_right _ zero_lt_one
    have hnhds : Set.Iio C ∈ 𝓝 ‖A x₀‖ := Iio_mem_nhds hIio
    exact hAnorm.eventually hnhds
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfactor, hAevent] with x hfx hAx
  exact norm_fderiv_le_of_cube_smul hfx hAx.le
