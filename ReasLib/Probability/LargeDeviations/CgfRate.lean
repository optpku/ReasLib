/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.Basic
public import ReasLib.Analysis.Convex.Conjugate.Restricted
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Probability.Moments.MGF

/-!
# Rate functions from cumulant-generating functions

The supremum over real `t` of `t * x - cgf X P t` defines the Legendre rate
at `x`. The module identifies it with the whole-space convex conjugate of the
ordinary cumulant-generating function. It also shows that the conjugate of the
extended log-moment-generating function is zero everywhere when the probability
law has finite exponential moments only at the zero tilt.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

open scoped ProbabilityTheory

@[expose] public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Legendre-transform rate function associated with the cumulant-generating function of `X`
under the measure `P`. -/
def legendreCgfRateFunction (X : Ω → ℝ) (P : Measure Ω) (x : ℝ) : EReal :=
  sSup (Set.range fun t : ℝ ↦ ((t * x - cgf X P t : ℝ) : EReal))

/-- The rate function at `x` is the whole-space convex conjugate of the ordinary
cumulant-generating function of `X` under `P`, evaluated at `x`. -/
theorem legendreCgfRateFunction_eq_conjugateFunctional
    (X : Ω → ℝ) (P : Measure Ω) (x : ℝ) :
    legendreCgfRateFunction X P x =
      ConvexAnalysis.conjugateFunctional Set.univ (cgf X P) x := by
  rw [ConvexAnalysis.conjugateFunctional_univ_eq_sSup_range, legendreCgfRateFunction]
  simp only [Real.inner_apply]

/-- If the exponential-integrability domain of `X` under the probability measure `P` is `{0}`,
the Fenchel conjugate of the extended logarithmic moment-generating function is identically zero. -/
theorem conjugate_extendedCgf_eq_zero_of_domain_eq_singleton
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hSet : integrableExpSet X P = ({0} : Set ℝ)) :
    ∀ x : ℝ, conjugate_function_primal (Λ(X; P)) x = 0 := by
  intro x
  rw [conjugate_function_primal_real_apply]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨t, rfl⟩
    change (((t * x : ℝ) : EReal) - Λ(X; P) t) ≤ 0
    by_cases ht : t = 0
    · -- Proof comment: the distinguished `t = 0` summand is exactly `0`.
      rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet (X := X) (P := P)]
      · simp [ht]
      · simp [hSet, ht]
    · -- Proof comment: every nonzero tilt leaves the effective domain, so the summand is `⊥`.
      rw [extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet (X := X) (P := P)]
      · simp
      · simp [hSet, ht]
  · -- Proof comment: the `t = 0` summand belongs to the defining range and equals `0`.
    let f : ℝ → EReal := fun t ↦ ((t * x : ℝ) : EReal) - Λ(X; P) t
    have hmem : f 0 ∈ Set.range f := ⟨0, rfl⟩
    have hzero : f 0 = 0 := by
      change (((0 * x : ℝ) : EReal) - Λ(X; P) 0) = 0
      rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet (X := X) (P := P)]
      · simp
      · simp [hSet]
    have hle : f 0 ≤ sSup (Set.range f) := le_sSup hmem
    rw [hzero] at hle
    exact hle

end ProbabilityTheory
