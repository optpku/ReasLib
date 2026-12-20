/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.DyadicPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Increment bounds on clipped dyadic grids

For a real process on a finite time interval, the dyadic exceedance event
at level `n` occurs when an adjacent increment on the clipped grid exceeds
`2^(-q n)`. Outside this event, the threshold also bounds the difference
between rounded-up samples of times within one mesh width. Avoiding the
event on the finer grid bounds the difference between successive
approximations of the same time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open TimePartition
open scoped NNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- The threshold for a dyadic increment at level `n` and exponent `q` is
the real number `2^{-q n}`. -/
noncomputable def dyadicStepThreshold (q : ℝ≥0) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((q : ℝ) * n))

/-- The bad event for a dyadic row consists of samples for which an adjacent
clipped increment before the cutoff exceeds `2^{-q n}`. -/
protected def dyadicRowBadEvent
    (X : NNReal → Ω → ℝ) (T q : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∃ k < dyadicCutoff T n,
      dyadicStepThreshold q n <
        dist (X (clippedDyadicPoint T n (k + 1)) ω) (X (clippedDyadicPoint T n k) ω)}

/-- A starting level from which every clipped dyadic row avoids the increment exceedance event
for the given sample. -/
noncomputable def dyadicRowBadEvent.eventualAvoidanceStart
    {X : NNReal → Ω → ℝ} {T q : ℝ≥0} {ω : Ω}
    (hgood : ∀ᶠ n in Filter.atTop, ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp hgood)

/-- Every row at or beyond the chosen starting level avoids the increment exceedance event
for the given sample. -/
lemma dyadicRowBadEvent.eventualAvoidanceStart_spec
    {X : NNReal → Ω → ℝ} {T q : ℝ≥0} {ω : Ω}
    (hgood : ∀ᶠ n in Filter.atTop, ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) :
    ∀ n ≥ ProbabilityTheory.dyadicRowBadEvent.eventualAvoidanceStart hgood,
      ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q n :=
  Classical.choose_spec (Filter.eventually_atTop.mp hgood)

/-- Outside the bad event, every adjacent clipped increment before the
row cutoff is bounded by `2^{-q n}`. -/
lemma dyadicRowBadEvent.dist_le_of_notMem
    {X : NNReal → Ω → ℝ} {T q : ℝ≥0} {n k : ℕ} {ω : Ω}
    (hgood : ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q n)
    (hk : k < dyadicCutoff T n) :
    dist (X (clippedDyadicPoint T n (k + 1)) ω) (X (clippedDyadicPoint T n k) ω) ≤
      dyadicStepThreshold q n := by
  -- Proof comment: if one adjacent increment were larger than the threshold, that witness would
  -- place `ω` back into the bad event by definition.
  by_contra hdist
  exact hgood ⟨k, hk, lt_of_not_ge hdist⟩

/-- On a good dyadic row, the process values at the clipped right-dyadic
approximations of two ordered times in `[0, T]` within one mesh length differ by at most
the row threshold. -/
lemma dyadicRowBadEvent.dist_pair_le_of_notMem
    {X : NNReal → Ω → ℝ} {T q : ℝ≥0} {s t : NNReal} {n : ℕ} {ω : Ω}
    (_hsT : s ≤ T)
    (htT : t ≤ T)
    (hst : s ≤ t)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n)
    (hgood : ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) :
    dist (X (clippedDyadicCeilPoint T n t) ω) (X (clippedDyadicCeilPoint T n s) ω) ≤
      dyadicStepThreshold q n := by
  let i := dyadicCeilIndex n s
  let j := dyadicCeilIndex n t
  have hij_le : j ≤ i + 1 :=
    dyadicCeilIndex_le_succ_of_dist_le hst hclose
  have hij_mono : i ≤ j := dyadicCeilIndex_monotone n hst
  by_cases hij : i = j
  · -- Proof comment: if the dyadic indices coincide, then the clipped approximants are equal.
    have hsame : clippedDyadicCeilPoint T n t = clippedDyadicCeilPoint T n s := by
      change clippedDyadicPoint T n j = clippedDyadicPoint T n i
      rw [hij]
    have hnonneg : 0 ≤ dyadicStepThreshold q n := by
      unfold dyadicStepThreshold
      positivity
    simpa [hsame] using hnonneg
  · have hj_eq : j = i + 1 := by
      omega
    have hj_le_cutoff : j ≤ dyadicCutoff T n := dyadicCeilIndex_le_cutoff htT n
    have hi_lt_cutoff : i < dyadicCutoff T n := by
      omega
    have hrow :
        dist (X (clippedDyadicPoint T n (i + 1)) ω) (X (clippedDyadicPoint T n i) ω) ≤
          dyadicStepThreshold q n :=
      ProbabilityTheory.dyadicRowBadEvent.dist_le_of_notMem
        (X := X) (T := T) (q := q) (n := n) hgood hi_lt_cutoff
    -- Proof comment: if the indices differ, they are consecutive, so the row-good estimate
    -- applies directly to that adjacent pair.
    change dist (X (clippedDyadicPoint T n j) ω) (X (clippedDyadicPoint T n i) ω) ≤ _
    rwa [hj_eq]

/-- If the finer dyadic row is good, the process values at successive
clipped right-dyadic approximations of a time in `[0, T]` differ by at most the finer row
threshold. -/
lemma dyadicRowBadEvent.dist_step_le_of_notMem
    {X : NNReal → Ω → ℝ} {T q : ℝ≥0} {t : NNReal} {n : ℕ} {ω : Ω}
    (htT : t ≤ T)
    (hgood : ω ∉ ProbabilityTheory.dyadicRowBadEvent (X := X) T q (n + 1)) :
    dist (X (clippedDyadicCeilPoint T (n + 1) t) ω) (X (clippedDyadicCeilPoint T n t) ω) ≤
      dyadicStepThreshold q (n + 1) := by
  let j := dyadicCeilIndex n t
  let j' := dyadicCeilIndex (n + 1) t
  have hcoarse :
      clippedDyadicCeilPoint T n t = clippedDyadicPoint T (n + 1) (2 * j) := by
    -- Proof comment: the coarse clipped approximant reappears on the refined row at the doubled
    -- coarse index.
    change clippedDyadicPoint T n j = clippedDyadicPoint T (n + 1) (2 * j)
    exact clippedDyadicPoint_refine_even T n j
  have ⟨hj'le, htwice_le⟩ : j' ≤ 2 * j ∧ 2 * j ≤ j' + 1 := dyadicCeilIndex_refine_bounds t n
  by_cases hsame : j' = 2 * j
  · -- Proof comment: in the equal-index case the two clipped approximants coincide exactly.
    have hsamePoint : clippedDyadicCeilPoint T (n + 1) t = clippedDyadicCeilPoint T n t := by
      calc
        clippedDyadicCeilPoint T (n + 1) t = clippedDyadicPoint T (n + 1) j' := rfl
        _ = clippedDyadicPoint T (n + 1) (2 * j) := by rw [hsame]
        _ = clippedDyadicCeilPoint T n t := hcoarse.symm
    have hnonneg : 0 ≤ dyadicStepThreshold q (n + 1) := by
      unfold dyadicStepThreshold
      positivity
    simpa [hsamePoint] using hnonneg
  · have hadj : j' + 1 = 2 * j := by
      omega
    have hj_le : j ≤ dyadicCutoff T n := by
      exact dyadicCeilIndex_le_cutoff htT n
    have h2j_le : 2 * j ≤ dyadicCutoff T (n + 1) := by
      -- Proof comment: doubling a valid coarse-row index keeps it inside the refined-row cutoff.
      calc
        2 * j ≤ 2 * dyadicCutoff T n := Nat.mul_le_mul_left 2 hj_le
        _ = dyadicCutoff T (n + 1) := by
          unfold dyadicCutoff
          simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hj'_lt : j' < dyadicCutoff T (n + 1) := by
      omega
    have hrow :
        dist (X (clippedDyadicPoint T (n + 1) (j' + 1)) ω) (X (clippedDyadicPoint T (n + 1) j') ω) ≤
          dyadicStepThreshold q (n + 1) :=
      ProbabilityTheory.dyadicRowBadEvent.dist_le_of_notMem
        (X := X) (T := T) (q := q) (n := n + 1) hgood hj'_lt
    -- Proof comment: in the adjacent-index case, the two clipped approximants are neighboring
    -- refined-row points, so the row-good bound applies directly.
    calc
      dist (X (clippedDyadicCeilPoint T (n + 1) t) ω) (X (clippedDyadicCeilPoint T n t) ω)
          = dist (X (clippedDyadicPoint T (n + 1) j') ω)
              (X (clippedDyadicPoint T (n + 1) (j' + 1)) ω) := by
                rw [show clippedDyadicCeilPoint T (n + 1) t = clippedDyadicPoint T (n + 1) j' by rfl,
                  hcoarse, hadj]
      _ = dist (X (clippedDyadicPoint T (n + 1) (j' + 1)) ω)
            (X (clippedDyadicPoint T (n + 1) j') ω) := by
              rw [dist_comm]
      _ ≤ dyadicStepThreshold q (n + 1) := hrow

/-- The dyadic step threshold at level `n` is the `n`-th power of the geometric ratio `2⁻ᑫ`. -/
lemma dyadicStepThreshold_eq_geomRatio_pow
    (q : ℝ≥0) (n : ℕ) :
    dyadicStepThreshold q n = ((2 : ℝ) ^ (-(q : ℝ))) ^ n := by
  -- Proof comment: rewrite the row threshold `2^{-q n}` as a genuine geometric sequence in `n`.
  calc
    dyadicStepThreshold q n = (2 : ℝ) ^ (-((q : ℝ) * n)) := rfl
    _ = (2 : ℝ) ^ ((-(q : ℝ)) * n) := by congr 1; ring
    _ = ((2 : ℝ) ^ (-(q : ℝ))) ^ n := by
          rw [← Real.rpow_natCast, Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]

/-- The dyadic mesh `2^{-n}` at level `n` is the natural power `(1 / 2)^n`. -/
lemma dyadicMesh_eq_halfPow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
  -- Proof comment: convert the negative real power into an inverse and then back into a nat power.
  rw [Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ))]
  rw [Real.rpow_natCast]
  simp [one_div]

/-- The dyadic step threshold at exponent `q` is the `q`-th power of the dyadic mesh. -/
lemma dyadicStepThreshold_eq_meshRpow
    (q : ℝ≥0) (n : ℕ) :
    dyadicStepThreshold q n = ((1 / 2 : ℝ) ^ n) ^ (q : ℝ) := by
  -- Proof comment: both sides are `2^{-q n}` written once as a geometric sequence in the row
  -- threshold and once as the `q`-th power of the dyadic mesh.
  calc
    dyadicStepThreshold q n = ((2 : ℝ) ^ (-(q : ℝ))) ^ n := dyadicStepThreshold_eq_geomRatio_pow q n
    _ = (2 : ℝ) ^ ((-(q : ℝ)) * n) := by
          rw [← Real.rpow_natCast, Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = (2 : ℝ) ^ ((-(n : ℝ)) * (q : ℝ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ (-(n : ℝ))) ^ (q : ℝ) := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    _ = ((1 / 2 : ℝ) ^ n) ^ (q : ℝ) := by rw [dyadicMesh_eq_halfPow]

end ProbabilityTheory
