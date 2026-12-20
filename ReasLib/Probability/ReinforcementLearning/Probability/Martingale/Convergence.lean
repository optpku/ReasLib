/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import ReasLib.Probability.Martingale.Convergence

/-!
# Robbins–Siegmund almost-supermartingale convergence

A nonnegative adapted process subject to a conditional contraction converges almost
surely to zero when the positive step sizes have divergent sum and summable squares.
-/

open Filter Finset
open scoped MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ m₀}
variable {f : ℕ → Ω → ℝ}

/-- A nonnegative adapted real process with measurable, integrable terms converges almost
surely to zero if each conditional expectation is bounded by the current value times
`1 - T n` plus `C * T n ^ 2`, with a fixed nonnegative `C` and positive step sizes
whose sum diverges and whose squares are summable. -/
theorem ae_tendsto_zero_of_almost_supermartingale
    (hAdapt : Adapted ℱ f)
    (hfm : ∀ n, Measurable (f n))
    (hfInt   : ∀ n, Integrable (f n) μ)
    (hfnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    {T : ℕ → ℝ}
    (hTpos   : ∀ n, 0 < T n)
    {hTsum : Tendsto (fun n => ∑ k ∈ range n, T k) atTop atTop}
    {hTsqsum : Summable (fun n => (T n) ^ 2)}
    (hAlmostSupermartingale :
      ∃ C ≥ 0, ∀ n, μ[f (n + 1) | ℱ n] ≤ᵐ[μ] (fun ω => (1 - T n) * f n ω + C * T n ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC, hDrift⟩ := hAlmostSupermartingale
  let D : ℕ → Ω → ℝ := fun n ω => T n * f n ω
  have hDInt (n : ℕ) : Integrable (D n) μ :=
    ⟨((hfm n).const_mul (T n)).aestronglyMeasurable,
      ((hfInt n).const_mul (T n)).hasFiniteIntegral⟩
  have hDNonneg (n : ℕ) : 0 ≤ᵐ[μ] D n :=
    (hfnonneg n).mono fun ω hω => mul_nonneg (hTpos n).le hω
  have hCond (n : ℕ) :
      μ[f (n + 1) | ℱ n] ≤ᵐ[μ] (fun ω => f n ω - D n ω + C * T n ^ 2) := by
    simpa only [D, sub_mul, one_mul] using hDrift n
  have hConv := ae_exists_tendsto_and_summable_of_condExp_le hAdapt hfInt hfnonneg
    hDInt hDNonneg (fun n => mul_nonneg hC (sq_nonneg (T n))) (hTsqsum.mul_left C) hCond
  filter_upwards [hConv, ae_all_iff.mpr hfnonneg] with ω hω hNonneg
  obtain ⟨⟨c, hc⟩, hSum⟩ := hω
  have hcNonneg : 0 ≤ c := ge_of_tendsto' hc hNonneg
  have hcZero : c = 0 := by
    by_contra hcNe
    have hcPos : 0 < c := lt_of_le_of_ne hcNonneg (Ne.symm hcNe)
    have hε : 0 < c / 2 := half_pos hcPos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually (eventually_gt_nhds (half_lt_self hcPos)))
    have hTail : Summable (fun n => D (n + N) ω) := (summable_nat_add_iff N).2 hSum
    have hScaled : Summable (fun n => T (n + N) * (c / 2)) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hTpos (n + N)).le hε.le)
        (fun n => mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)).le
          (hTpos (n + N)).le)
        hTail
    have hShift : Summable (fun n => T (n + N)) := by
      simpa only [mul_assoc, mul_inv_cancel₀ hε.ne', mul_one] using hScaled.mul_right (c / 2)⁻¹
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (hTpos n).le)).2
      hTsum ((summable_nat_add_iff N).1 hShift)
  simpa only [hcZero] using hc

end MeasureTheory
