/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.Basic

/-!
# Stopping a martingale at a deterministic time

Stopping at a fixed time `T` clips each time argument to `min t T`.
For a real-valued martingale on a finite measure space, each stopped slice
is almost everywhere the conditional expectation of the terminal value
`X T` at the clipped filtration stage. The stopped family is therefore
uniformly integrable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- Deterministic stopping at time `T` is just time clipping by
`min t T`. -/
lemma stoppedProcessConstTime_eq_min
    {X : NNReal → Ω → ℝ} (T t : NNReal) :
    stoppedProcess X (fun _ ↦ (T : ENNReal)) t = X (min t T) := by
  ext ω
  -- Proof comment: unfold deterministic stopping and split on whether `t` is before or after
  -- the fixed horizon `T`.
  rw [stoppedProcess]
  change X ((min (t : ENNReal) T).untopA) ω = X (min t T) ω
  by_cases ht : t ≤ T
  · have hmin : min (t : ENNReal) T = t := by
      exact min_eq_left (by exact_mod_cast ht)
    have htop : (t : ENNReal) ≠ ⊤ := by
      simp
    rw [hmin]
    have hUntop : WithTop.untop (t : ENNReal) htop = t := by
      exact WithTop.coe_inj.mp (WithTop.coe_untop (t : ENNReal) htop)
    rw [WithTop.untopA_eq_untop htop, hUntop]
    simp [min_eq_left ht]
  · have hTt : T ≤ t := le_of_not_ge ht
    have hmin : min (t : ENNReal) T = T := by
      exact min_eq_right (by exact_mod_cast hTt)
    have htop : (T : ENNReal) ≠ ⊤ := by
      simp
    rw [hmin]
    have hUntop : WithTop.untop (T : ENNReal) htop = T := by
      exact WithTop.coe_inj.mp (WithTop.coe_untop (T : ENNReal) htop)
    rw [WithTop.untopA_eq_untop htop, hUntop]
    simp [min_eq_right hTt]

variable [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {ℱ : Filtration NNReal mΩ}

/-- Conditioning the fixed terminal value `X T` along the clipped
filtration `ℱ (min t T)` gives a martingale in the original filtration. -/
private lemma martingaleCondExpConstTime
    [IsFiniteMeasure μ] {X : NNReal → Ω → ℝ}
    (hX : Martingale X ℱ μ) (T : NNReal) :
    Martingale (fun t ω ↦ μ[X T | ℱ (min t T)] ω) ℱ μ := by
  -- Proof comment: before time `T` this is the tower property, and after time `T` the
  -- conditional expectation has stabilized at the terminal slice `X T`.
  refine ⟨?_, ?_⟩
  · intro t
    exact stronglyMeasurable_condExp.mono (ℱ.mono (min_le_left t T))
  · intro s t hst
    by_cases hs : s ≤ T
    · have hsle : s ≤ min t T := le_min hst hs
      simpa [min_eq_left hs] using
        (condExp_condExp_of_le (ℱ.mono hsle) (ℱ.le (min t T)) :
          μ[μ[X T | ℱ (min t T)] | ℱ s] =ᵐ[μ] μ[X T | ℱ s])
    · have hTs : T ≤ s := le_of_not_ge hs
      have hTt : T ≤ t := hTs.trans hst
      have hTT : μ[X T | ℱ T] = X T :=
        condExp_of_stronglyMeasurable (ℱ.le T) (hX.stronglyMeasurable T) (hX.integrable T)
      have hEqt : (fun ω ↦ μ[X T | ℱ (min t T)] ω) =ᵐ[μ] X T := by
        exact Filter.EventuallyEq.of_eq (by simpa [min_eq_right hTt] using hTT)
      have hEqs : (fun ω ↦ μ[X T | ℱ (min s T)] ω) =ᵐ[μ] X T := by
        exact Filter.EventuallyEq.of_eq (by simpa [min_eq_right hTs] using hTT)
      have hcond : μ[X T | ℱ s] = X T :=
        condExp_of_stronglyMeasurable (ℱ.le s)
          ((hX.stronglyMeasurable T).mono (ℱ.mono hTs)) (hX.integrable T)
      have hleft :
          μ[(fun ω ↦ μ[X T | ℱ (min t T)] ω) | ℱ s] =ᵐ[μ] μ[X T | ℱ s] :=
        condExp_congr_ae hEqt
      have hright :
          μ[X T | ℱ s] =ᵐ[μ] fun ω ↦ μ[X T | ℱ (min s T)] ω := by
        exact (Filter.EventuallyEq.of_eq hcond).trans hEqs.symm
      exact hleft.trans hright

/-- For a martingale `X` on a finite measure space, the value stopped at deterministic time
`T` agrees almost everywhere at each time `t` with the conditional expectation of `X T`
given `ℱ (min t T)`. -/
lemma stoppedProcessConstTime_ae_eq_condExp
    [IsFiniteMeasure μ] {X : NNReal → Ω → ℝ}
    (hX : Martingale X ℱ μ) (T t : NNReal) :
    stoppedProcess X (fun _ ↦ (T : ENNReal)) t =ᵐ[μ] fun ω ↦ μ[X T | ℱ (min t T)] ω := by
  -- Proof comment: before `T` this is the martingale identity, and after `T` both sides equal
  -- the terminal slice `X T`.
  by_cases ht : t ≤ T
  · simpa [stoppedProcessConstTime_eq_min, min_eq_left ht] using (hX.condExp_ae_eq ht).symm
  · have hTt : T ≤ t := le_of_not_ge ht
    have hTT : μ[X T | ℱ T] = X T :=
      condExp_of_stronglyMeasurable (ℱ.le T) (hX.stronglyMeasurable T) (hX.integrable T)
    exact Filter.EventuallyEq.of_eq (by
      simpa [stoppedProcessConstTime_eq_min, min_eq_right hTt] using hTT.symm)

/-- On a finite measure space, stopping a martingale at a deterministic
time gives a uniformly integrable martingale. -/
lemma martingaleUniformIntegrable_stoppedProcessConstTime
    [IsFiniteMeasure μ] {X : NNReal → Ω → ℝ}
    (hX : Martingale X ℱ μ) (T : NNReal) :
    Martingale (stoppedProcess X (fun _ ↦ (T : ENNReal))) ℱ μ ∧
      UniformIntegrable (stoppedProcess X (fun _ ↦ (T : ENNReal))) 1 μ := by
  let N : NNReal → Ω → ℝ := fun t ω ↦ μ[X T | ℱ (min t T)] ω
  have hN_mart : Martingale N ℱ μ := martingaleCondExpConstTime hX T
  have hStopped_strong : StronglyAdapted ℱ (stoppedProcess X (fun _ ↦ (T : ENNReal))) := by
    intro t
    -- Proof comment: the deterministic stop at `T` is just evaluation at `min t T`.
    simpa [N, stoppedProcessConstTime_eq_min] using
      ((hX.stronglyMeasurable (min t T)).mono (ℱ.mono (min_le_left t T)))
  have hStopped_eq :
      ∀ t : NNReal,
        N t =ᵐ[μ] stoppedProcess X (fun _ ↦ (T : ENNReal)) t := by
    intro t
    exact (stoppedProcessConstTime_ae_eq_condExp hX T t).symm
  have hStopped_mart :
      Martingale (stoppedProcess X (fun _ ↦ (T : ENNReal))) ℱ μ :=
    MeasureTheory.Martingale.congr hN_mart hStopped_strong hStopped_eq
  have hUI_N : UniformIntegrable N 1 μ := by
    -- Proof comment: conditional expectations of the integrable terminal slice `X T` are
    -- uniformly integrable as a family.
    simpa [N] using
      (hX.integrable T).uniformIntegrable_condExp fun t : NNReal ↦ ℱ.le (min t T)
  exact ⟨hStopped_mart, hUI_N.ae_eq hStopped_eq⟩

end ProbabilityTheory
