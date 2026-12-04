/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.UniformRemainder
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Defect estimates for affine cocycles

A differentiated affine cocycle identity splits the successor's first-order
secant defect into the successor linear map applied to the predecessor defect
and remainders from the linear coefficient, translation, and base increment.
If the linear map has norm at most `p` and the remainders have total norm at
most `η * ‖s‖` for a successor increment `s`, the successor defect has norm at
most `p` times the predecessor defect norm plus `η * ‖s‖`.
-/

public section

namespace LocalCutoff.GraphTransform

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under the differentiated cocycle identity, the two-point defect splits into
the successor coefficient applied to the predecessor defect, plus the linear
coefficient, translation, and base-map remainder terms. -/
theorem affineCocycle_defect_decomposition
    (A₀ A₁ A' : X →L[ℝ] X) (b₀ b₁ b' w₀ w₁ d₀ d₁ : X)
    (f' Δ s : ℝ)
    (hderivative : f' • d₁ = A' w₀ + A₀ d₀ + b') :
    (A₁ w₁ + b₁) - (A₀ w₀ + b₀) - s • d₁ =
      A₁ (w₁ - w₀ - Δ • d₀) +
        (((A₁ - A₀) w₀ - Δ • A' w₀) +
          (A₁ - A₀) (Δ • d₀) +
          (b₁ - b₀ - Δ • b') +
          (f' * Δ - s) • d₁) := by
  -- Expand the linear terms, then substitute the differentiated cocycle so
  -- every first-order contribution cancels in the displayed remainder form.
  simp only [sub_apply, map_sub, map_smul]
  have hscalar : (f' * Δ) • d₁ = Δ • (f' • d₁) := by
    rw [smul_smul, mul_comm]
  rw [sub_smul, hscalar]
  rw [hderivative]
  simp only [smul_add, smul_sub]
  abel

/-- Under the differentiated cocycle identity, if the successor coefficient has
operator norm at most `p` and the forcing norm is at most `η * ‖s‖`, the
successor defect norm is at most `p` times the predecessor defect norm plus
`η * ‖s‖`. -/
theorem affineCocycle_defect_norm_le
    (A₀ A₁ A' : X →L[ℝ] X) (b₀ b₁ b' w₀ w₁ d₀ d₁ : X)
    (f' Δ s p η : ℝ)
    (hderivative : f' • d₁ = A' w₀ + A₀ d₀ + b')
    (hA₁ : ‖A₁‖ ≤ p)
    (hforcing :
      ‖((A₁ - A₀) w₀ - Δ • A' w₀) +
          (A₁ - A₀) (Δ • d₀) +
          (b₁ - b₀ - Δ • b') +
          (f' * Δ - s) • d₁‖ ≤ η * ‖s‖) :
    ‖(A₁ w₁ + b₁) - (A₀ w₀ + b₀) - s • d₁‖ ≤
      p * ‖w₁ - w₀ - Δ • d₀‖ + η * ‖s‖ := by
  -- Rewrite by the exact decomposition, then bound the principal affine term
  -- and the collected first-order forcing separately.
  rw [affineCocycle_defect_decomposition A₀ A₁ A' b₀ b₁ b' w₀ w₁ d₀ d₁
    f' Δ s hderivative]
  calc
    ‖A₁ (w₁ - w₀ - Δ • d₀) +
        (((A₁ - A₀) w₀ - Δ • A' w₀) +
          (A₁ - A₀) (Δ • d₀) +
          (b₁ - b₀ - Δ • b') +
          (f' * Δ - s) • d₁)‖ ≤
        ‖A₁ (w₁ - w₀ - Δ • d₀)‖ +
          ‖((A₁ - A₀) w₀ - Δ • A' w₀) +
            (A₁ - A₀) (Δ • d₀) +
            (b₁ - b₀ - Δ • b') +
            (f' * Δ - s) • d₁‖ := norm_add_le _ _
    _ ≤ ‖A₁‖ * ‖w₁ - w₀ - Δ • d₀‖ + η * ‖s‖ :=
      add_le_add (A₁.le_opNorm _) hforcing
    _ ≤ p * ‖w₁ - w₀ - Δ • d₀‖ + η * ‖s‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _)) le_rfl

end LocalCutoff.GraphTransform
