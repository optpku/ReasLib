/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convergent sequences of natural numbers in the reals

A convergent real sequence whose terms are natural numbers is eventually
constant. All sufficiently late terms lie within distance `1 / 2` of the
limit, so any two of them are less than one unit apart. Distinct natural
numbers have distance at least one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 11,
  for the application to the voter model.
-/

public section

open scoped Topology

/-- A real sequence whose values are all natural numbers is eventually
constant once it converges. -/
theorem Filter.eventuallyConst_of_tendsto_natCast {f : ℕ → ℝ} {l : ℝ}
    (hf_nat : ∀ n, ∃ k : ℕ, f n = k) (hf_tendsto : Filter.Tendsto f Filter.atTop (𝓝 l)) :
    Filter.EventuallyConst f Filter.atTop := by
  have hHalf :
      ∀ᶠ n in Filter.atTop, |f n - l| < (1 / 2 : ℝ) := by
    have hBall : ∀ᶠ n in Filter.atTop, f n ∈ Metric.ball l (1 / 2 : ℝ) :=
      hf_tendsto.eventually (Metric.ball_mem_nhds l (by norm_num))
    simpa [Metric.mem_ball, Real.dist_eq] using hBall
  rcases Filter.eventually_atTop.1 hHalf with ⟨n0, hn0⟩
  obtain ⟨k0, hk0⟩ := hf_nat n0
  rw [Filter.eventuallyConst_atTop]
  refine ⟨n0, ?_⟩
  intro n hn
  obtain ⟨kn, hkn⟩ := hf_nat n
  have hClose0 : |(k0 : ℝ) - l| < (1 / 2 : ℝ) := by simpa [hk0] using hn0 n0 le_rfl
  have hCloseN : |(kn : ℝ) - l| < (1 / 2 : ℝ) := by simpa [hkn] using hn0 n hn
  have hDiff : -1 < (kn : ℝ) - k0 ∧ (kn : ℝ) - k0 < 1 := by
    have hAbs :
        |(kn : ℝ) - k0| < 1 := by
      have hLe : |(kn : ℝ) - k0| ≤ |(kn : ℝ) - l| + |(k0 : ℝ) - l| := by
        simpa [abs_sub_comm, add_comm] using abs_sub_le (kn : ℝ) l k0
      have hLt : |(kn : ℝ) - l| + |(k0 : ℝ) - l| < 1 := by
        nlinarith [hCloseN, hClose0]
      exact lt_of_le_of_lt hLe hLt
    exact abs_lt.mp hAbs
  have hEqNat : kn = k0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hStep : (kn : ℝ) - k0 ≤ -1 := by
        have hCast : (kn : ℝ) + 1 ≤ k0 := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      linarith
    · have hStep : (1 : ℝ) ≤ (kn : ℝ) - k0 := by
        have hCast : (k0 : ℝ) + 1 ≤ kn := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
      linarith
  -- Proof comment: once two natural-valued terms lie within `1 / 2` of the same limit, they
  -- must coincide.
  rw [hkn, hk0, hEqNat]
