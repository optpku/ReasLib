/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/StartupClock.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives based at zero

The primitive of a continuous function vanishes at zero and its increments
are interval integrals. For real-valued functions, positivity on the positive
half-line suffices for nonnegativity there.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The oriented integral of `f` from zero to the given argument. -/
def fromZero (f : ℝ → E) (t : ℝ) : E := ∫ s in 0..t, f s

/-- The primitive is normalized to vanish at zero. -/
theorem fromZero_zero (f : ℝ → E) : fromZero f 0 = 0 := by
  simp [fromZero]

/-- The increment between arbitrary endpoints is the corresponding oriented integral. -/
theorem fromZero_sub {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    fromZero f b - fromZero f a = ∫ x in a..b, f x :=
  integral_interval_sub_left (hf.intervalIntegrable 0 b) (hf.intervalIntegrable 0 a)

/-- A continuous integrand gives a continuous primitive. -/
theorem continuous_fromZero {f : ℝ → E} (hf : Continuous f) : Continuous (fromZero f) :=
  continuous_primitive (μ := volume) (fun a b ↦ hf.intervalIntegrable a b) 0

/-- Differentiation recovers the continuous integrand. -/
theorem hasDerivAt_fromZero [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fromZero f) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Nonnegativity on the positive half-line passes to the primitive there. -/
theorem fromZero_nonneg {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fromZero f t :=
  integral_nonneg ht (fun s hs ↦ hf s hs.1)

/-- A continuous nonnegative integrand has a monotone primitive. -/
theorem monotone_fromZero (f : ℝ → ℝ) (hf : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) : Monotone (fromZero f) := by
  intro a b hab
  rw [← sub_nonneg, fromZero_sub hf]
  exact integral_nonneg_of_forall hab hf_nonneg

end intervalIntegral
