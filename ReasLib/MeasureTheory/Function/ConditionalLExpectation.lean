/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Monotone convergence for conditional Lebesgue expectation

For an almost surely increasing sequence of almost everywhere
measurable extended nonnegative functions, conditioning its pointwise
supremum agrees almost surely with taking the supremum of its
conditional Lebesgue expectations. The conditioning σ-algebra is a
sub-σ-algebra and the measure trimmed to it is σ-finite.
-/

public section

open Filter
open scoped ENNReal MeasureTheory

namespace MeasureTheory

/-- Conditional Lebesgue expectation commutes almost surely with the pointwise supremum of an
almost surely increasing, termwise a.e. measurable sequence of `ℝ≥0∞`-valued functions, provided
the conditioning σ-algebra is a sub-σ-algebra and the trimmed measure is σ-finite. -/
theorem iSup_condLExp_ae_eq {Ω : Type*} {mΩ ℱ : MeasurableSpace Ω}
    (hℱ : ℱ ≤ mΩ) {P : Measure[mΩ] Ω} [SigmaFinite (P.trim hℱ)]
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω) :
    (fun ω ↦ ⨆ n, P⁻[f n | ℱ] ω) =ᵐ[P] P⁻[(fun ω ↦ ⨆ n, f n ω) | ℱ] := by
  have hmeas (n : ℕ) : Measurable[ℱ] (P⁻[f n | ℱ]) := measurable_condLExp ℱ P (f n)
  have hstep (n : ℕ) : ∀ᵐ ω ∂P, P⁻[f n | ℱ] ω ≤ P⁻[f n.succ | ℱ] ω :=
    condLExp_mono (hmono.mono fun _ hω ↦ hω (Nat.le_succ n))
  refine ae_eq_condLExp hℱ P _ (Measurable.iSup hmeas) ?_
  intro s hs
  calc
    ∫⁻ ω in s, ⨆ n, P⁻[f n | ℱ] ω ∂P
        = ⨆ n, ∫⁻ ω in s, P⁻[f n | ℱ] ω ∂P :=
          lintegral_iSup_ae (fun n ↦ (hmeas n).mono hℱ le_rfl)
            (fun n ↦ ae_restrict_of_ae (hstep n))
    _ = ⨆ n, ∫⁻ ω in s, f n ω ∂P := by
          congr with n
          exact setLIntegral_condLExp hℱ P (f n) hs
    _ = ∫⁻ ω in s, ⨆ n, f n ω ∂P :=
          (lintegral_iSup' (fun n ↦ (hf n).restrict) (ae_restrict_of_ae hmono)).symm

end MeasureTheory
