/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.Process.Predictable
import Mathlib.Tactic.Ring

/-!
# Discrete stochastic integrals

The integral of `H` against `X` up to time `n` is the sum of the stakes
`H (k + 1)` times the increments `X (k + 1) - X k` for `k < n`.
The integral of the constant stake one telescopes to the change in `X` from
its initial value.

Strong predictability of the integrand and adaptedness of the integrator imply
adaptedness of the integral. On a finite measure space, timewise integrability
of the integrator and a uniform bound in the sample point at each time for the
strongly predictable integrand imply integrability of each finite sum.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped BigOperators

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

/-- A real-valued discrete process is locally bounded if, at each fixed time, it is bounded
uniformly in the sample point. The bound may depend on the time and is required to be
nonnegative. -/
@[expose] def IsLocallyBoundedProcess (H : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |H n ω| ≤ R

/-- The constant real-valued process `1` is locally bounded with bound `1` at every time. -/
lemma isLocallyBoundedProcess_one :
    IsLocallyBoundedProcess (Ω := Ω) (fun _ _ ↦ (1 : ℝ)) := by
  intro n
  exact ⟨1, zero_le_one, fun ω ↦ by simp⟩

/-- The discrete stochastic integral of a real process `H` with respect to a
real process `X` is the process whose value at time `n` is the finite sum
`∑_{m=1}^n H_m (X_m - X_{m-1})`. In the `0`-based Lean indexing used here, this is written as a
sum over `k ∈ Finset.range n` with the increment from time `k` to time `k + 1`. When `X` is a
martingale, the same process is also called the martingale transform of `X`. -/
@[expose] def stochasticIntegral (H X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω ↦ ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω)

/-- The discrete stochastic integral evaluates pointwise as the finite sum of the stakes
against the successive increments of the integrator. -/
theorem stochasticIntegral_apply (H X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stochasticIntegral H X n ω =
      ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω) := by
  -- Unfold the definition: the theorem states exactly the defining finite sum.
  rfl

/-- The discrete stochastic integral of a predictable real-valued process `H` against an adapted
real-valued process `X` is adapted to the same filtration `ℱ`. At time `n`, each stake
`H (k + 1)` with `k < n` is measurable at time `k` by predictability and hence at time `n`.
Both `X (k + 1)` and `X k` are measurable at time `n` by adaptedness, so the finite sum of
stakes times increments is measurable at time `n`. -/
theorem stochasticIntegral_adapted [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {H X : ℕ → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (hX : Adapted ℱ X) :
    Adapted ℱ (stochasticIntegral H X) := by
  intro n
  change Measurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω))
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact ((hH.measurable_add_one k).measurable.mono (ℱ.mono hk.le) le_rfl).mul
    ((hX.measurable_le (Nat.succ_le_of_lt hk)).sub (hX.measurable_le hk.le))

/-- The discrete stochastic integral changes by exactly the new stake
times the new increment of the integrator. -/
lemma stochasticIntegral_succ_sub (H X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stochasticIntegral H X (n + 1) ω - stochasticIntegral H X n ω =
      H (n + 1) ω * (X (n + 1) ω - X n ω) := by
  -- Expand the final partial sum and cancel the previously accumulated terms.
  simp [stochasticIntegral_apply, Finset.sum_range_succ]

/-- Integrating the constant stake process `1` against `X` telescopes to the
difference between the current value and the initial value. -/
lemma stochasticIntegral_one_eq_sub_initial (X : ℕ → Ω → ℝ) :
    stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X = fun n ω ↦ X n ω - X 0 ω := by
  ext n ω
  induction n with
  | zero =>
      -- At time `0` the stochastic integral is the empty sum.
      simp [stochasticIntegral_apply]
  | succ n ih =>
      -- The new summand adds the next increment, so the partial sums telescope.
      calc
        stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X (n + 1) ω
            = stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X n ω
                + (stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X (n + 1) ω
                    - stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X n ω) := by
              ring
        _ = stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X n ω + (X (n + 1) ω - X n ω) := by
              rw [stochasticIntegral_succ_sub]
              simp
        _ = X n ω - X 0 ω + (X (n + 1) ω - X n ω) := by
              rw [ih]
        _ = X (n + 1) ω - X 0 ω := by
              ring

/-- The stochastic integral of `X` with unit integrand is `X - X₀`, so adding back
the initial value at every time recovers `X`. -/
lemma stochasticIntegral_one_add_initial (X : ℕ → Ω → ℝ) :
    stochasticIntegral (fun _ _ ↦ (1 : ℝ)) X + (fun _ ↦ X 0) = X := by
  funext n ω
  simp [Pi.add_apply, stochasticIntegral_one_eq_sub_initial]

/-- Negating the integrator negates the discrete stochastic integral. -/
lemma stochasticIntegral_neg_right (H X : ℕ → Ω → ℝ) :
    stochasticIntegral H (-X) = -stochasticIntegral H X := by
  ext n ω
  induction n with
  | zero =>
      -- Both stochastic integrals vanish at time `0`.
      simp [stochasticIntegral_apply]
  | succ n ih =>
      -- Each new summand acquires a minus sign when the integrator is negated.
      calc
        stochasticIntegral H (-X) (n + 1) ω
            = stochasticIntegral H (-X) n ω
                + H (n + 1) ω * ((-X) (n + 1) ω - (-X) n ω) := by
                  simp [stochasticIntegral_apply, Finset.sum_range_succ]
        _ = (-stochasticIntegral H X) n ω
              + H (n + 1) ω * ((-X) (n + 1) ω - (-X) n ω) := by
                  rw [ih]
        _ = (-stochasticIntegral H X) (n + 1) ω := by
              simp [stochasticIntegral_apply, Finset.sum_range_succ]
              ring

/-- The discrete stochastic integral is the function-valued finite sum of the stakes
times the successive increments of the integrator. -/
lemma stochasticIntegral_eq_sum_mul_sub (H X : ℕ → Ω → ℝ) :
    stochasticIntegral H X =
      fun n ↦ ∑ k ∈ Finset.range n, H (k + 1) * (X (k + 1) - X k) := by
  funext n ω
  simp only [stochasticIntegral_apply, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]

variable [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- On a finite measure space, the discrete stochastic integral of a locally bounded predictable
integrand against a timewise integrable process is integrable at each time. -/
lemma stochasticIntegral_integrable [IsFiniteMeasure μ] {H X : ℕ → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (hH_bdd : IsLocallyBoundedProcess H)
    (hX_int : ∀ n, Integrable (X n) μ) :
    ∀ n, Integrable (stochasticIntegral H X n) μ := by
  intro n
  change Integrable (fun ω ↦ ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω)) μ
  refine integrable_finsetSum (Finset.range n) fun k _ ↦ ?_
  obtain ⟨C, _, hC⟩ := hH_bdd (k + 1)
  exact ((hX_int (k + 1)).sub (hX_int k)).bdd_mul
    ((hH.measurable_add_one k).mono (ℱ.le k)).aestronglyMeasurable
    (c := C) (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)

end ProbabilityTheory
