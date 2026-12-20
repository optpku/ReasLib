/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseDerivative
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg

/-!
# Cubic bounds from transverse factorization

When the derivative of the low second-leg gradient factor with respect to shape
and height is the cube of signed scale times a continuous linear-map coefficient,
the coefficient is bounded locally. A single positive constant therefore bounds
the derivative norm by a multiple of the absolute scale cubed near `(0, 2, 1)`.
-/

public section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-- If the transverse Fréchet derivative of the low second-leg gradient factor is eventually
the cube of the signed scale times `A x` near `(0, 2, 1)`, and `A` is continuous there, then
a single positive constant times the norm of the cubed scale bounds the derivative norm
throughout a neighborhood of that point. -/
theorem lowGradientTransverseFDeriv_norm_le_of_cubic_factorization
    {A : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    (hfactor : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2) =
        x.1 ^ (3 : ℕ) • A x)
    (hA : ContinuousAt A ((0, 2, 1) : ℝ × ℝ × ℝ)) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  apply eventually_transverse_fderiv_norm_le_of_cubic_factorization
    (g := fun ε z ↦ (gradientFactors ε z.1 z.2).1) (A := A)
    (x₀ := ((0, 2, 1) : ℝ × ℝ × ℝ))
  · exact hfactor
  · exact hA

end DFP.SecondLeg
