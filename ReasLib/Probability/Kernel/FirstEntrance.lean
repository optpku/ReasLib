/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Harmonic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# First-entrance extensions

The first-entrance extension retains the prescribed value on the target set.
At a starting point outside that set it takes the expectation of the datum
evaluated at the process stopped at its first entrance from time one.
Row integrability and the one-step averaging identity imply harmonicity
outside the target set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} {Ω : Type v} [MeasurableSpace Ω]

open scoped Classical in
/-- Extend the boundary datum `g` on `A` by the expectation under `P x` of `g` at the
stopped value of `X` for the first entrance into `A` at or after time `1`. -/
@[expose] def firstEntranceExtension
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (g : E → ℝ) : E → ℝ :=
  fun x ↦
    if x ∈ A then
      g x
    else
      ∫ ω, g (stoppedValue X (hittingAfter X A 1) ω) ∂(P x : Measure Ω)

/-- At each point in `A`, the first-entrance extension equals the boundary datum. -/
theorem firstEntranceExtension_eq_of_mem
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (g : E → ℝ)
    {x : E} (hx : x ∈ A) :
    firstEntranceExtension P X A g x = g x := by
  simp [firstEntranceExtension, hx]

/-- Off `A`, the first-entrance extension is the expectation under `P x` of the boundary
datum evaluated at the stopped value of `X` for entrance into `A` at or after time `1`. -/
theorem firstEntranceExtension_eq_of_not_mem
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (g : E → ℝ)
    {x : E} (hx : x ∉ A) :
    firstEntranceExtension P X A g x =
      ∫ ω, g (stoppedValue X (hittingAfter X A 1) ω) ∂(P x : Measure Ω) := by
  simp [firstEntranceExtension, hx]

/-- The first-entrance extension agrees with the prescribed boundary datum on the set `A`. -/
theorem firstEntranceExtension_eqOn
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (g : E → ℝ) :
    Set.EqOn (firstEntranceExtension P X A g) g A := by
  intro x hx
  exact firstEntranceExtension_eq_of_mem P X A g hx

/-- The first-entrance extension is harmonic outside `A` for `κ` if at every `x ∉ A` it is
integrable against the kernel row `κ x` and satisfies the one-step averaging identity. -/
theorem firstEntranceExtension_isHarmonicOutside
    [MeasurableSpace E] {κ : Kernel E E}
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (g : E → ℝ)
    (hfirstStep :
      ∀ ⦃x : E⦄, x ∉ A →
        Integrable (firstEntranceExtension P X A g) (κ x) ∧
          firstEntranceExtension P X A g x =
            ∫ y, firstEntranceExtension P X A g y ∂κ x) :
    IsHarmonicOutside κ A (firstEntranceExtension P X A g) := by
  apply (isHarmonicOutside_iff κ A (firstEntranceExtension P X A g)).2
  intro x hx
  exact hfirstStep hx

end ProbabilityTheory
