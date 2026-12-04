/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCertificate

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.SecondLeg

/-!
# Source-facing certificate for the transverse low-gradient estimate

This adapter keeps the owner-side calculation separate from the quotient plumbing.  Its fields
are exactly the eventual facts that a concrete residual calculation must provide.
-/

/-- Supporting fact: source-side eventual data for the transverse low-gradient
quotient, with coefficient maps `A` and `B` and a uniform quotient bound. -/
abbrev LowGradientTransverseSourceCertificate
    (x₀ : ℝ × ℝ × ℝ)
    (A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (C : ℝ) := LowGradientTransverseNeighborhoodCertificate x₀ A B C

/-- Supporting infrastructure: source-side numerator, denominator, frame, and coefficient data imply
the uniform cubic transverse derivative bound consumed by downstream estimates. -/
theorem lowGradientFactorTransverseFDeriv_norm_bound_of_sourceCertificate
    {x₀ : ℝ × ℝ × ℝ}
    {A B : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ}
    {C : ℝ}
    (source : LowGradientTransverseSourceCertificate x₀ A B C) :
    ∃ C > 0, ∀ᶠ x in 𝓝 x₀,
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦
        (gradientFactors x.1 z.1 z.2).1) (x.2.1, x.2.2)‖ ≤
        C * ‖x.1 ^ (3 : ℕ)‖ := by
  exact lowGradientFactorTransverseFDeriv_norm_bound_of_neighborhoodCertificate
    source

end DFP.SecondLeg
