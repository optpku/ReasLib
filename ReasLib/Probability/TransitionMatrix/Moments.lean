/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of stochastic rows

On a countable state space, the real-valued entries of a stochastic row sum to one.
If two rows are supported on the same set of at most three states, their first and
second moments under an injective real-valued observable determine whether they agree.
The proof reduces the row sums to finite sums and separates the masses with polynomials
that vanish at the other support values.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

universe v

namespace ProbabilityTheory

variable {E : Type v}

/-- The rowwise support data `Aₓ` contains every possible next state from `x` for
the transition matrix `p`. -/
@[expose] def HasStepSupportWithin (p : E → E → ℝ≥0∞) (A : E → Set E) : Prop :=
  ∀ ⦃x y : E⦄, p x y ≠ 0 → y ∈ A x

/-- The rowwise support data `Aₓ` has size at most three. -/
@[expose] def HasAtMostThreePointSet (A : E → Set E) : Prop :=
  ∀ x : E, ∃ a b c : E, ∀ ⦃y : E⦄, y ∈ A x → y = a ∨ y = b ∨ y = c

/-- The row of `p` at `x` is supported on at most three states. -/
@[expose] def HasAtMostThreePointStepSupportAt (p : E → E → ℝ≥0∞) (x : E) : Prop :=
  ∃ a b c : E, ∀ y : E, p x y ≠ 0 → y = a ∨ y = b ∨ y = c

/-- Each row of the transition matrix has support of size at most three. -/
@[expose] def HasAtMostThreePointStepSupport (p : E → E → ℝ≥0∞) : Prop :=
  ∀ x : E, HasAtMostThreePointStepSupportAt p x

/-- A fixed rowwise support container of size at most three yields the rowwise
three-point support hypothesis for the transition matrix `p`. -/
theorem HasAtMostThreePointSet.hasAtMostThreePointStepSupport
    {p : E → E → ℝ≥0∞} {A : E → Set E} (hA : HasAtMostThreePointSet A)
    (hpA : HasStepSupportWithin p A) :
    HasAtMostThreePointStepSupport p := by
  intro x
  rcases hA x with ⟨a, b, c, hAxc⟩
  refine ⟨a, b, c, ?_⟩
  intro y hy
  exact hAxc (hpA hy)

/-- Taking `toReal` commutes with the row sum of a stochastic matrix,
so the real row masses also sum to `1`. -/
theorem IsStochasticMatrix.tsum_toReal_eq_one
    {α : Type*} {p : α → α → ℝ≥0∞} (hp : IsStochasticMatrix p) (i : α) :
    ∑' j : α, (p i j).toReal = 1 := by
  -- Proof comment: every row entry is finite, so `ENNReal.tsum_toReal_eq` rewrites the row sum
  -- directly into the real-valued series.
  calc
    ∑' j : α, (p i j).toReal = (∑' j : α, p i j).toReal := by
      symm
      exact ENNReal.tsum_toReal_eq (fun j ↦ hp.entry_ne_top i j)
    _ = 1 := by simp [hp i]

/-- Once a finite support container `s` is fixed, every weighted row
series collapses to the corresponding finite sum over `s`. -/
private lemma rowWeightedTsum_eq_of_support_in_finset [Countable E]
    {p : E → E → ℝ≥0∞} {x : E} (s : Finset E)
    (hrow : ∀ y : E, p x y ≠ 0 → y ∈ s) (g : E → ℝ) :
    ∑' y : E, g y * (p x y).toReal = s.sum (fun y ↦ g y * (p x y).toReal) := by
  have hsupport :
      ∀ y ∉ s, g y * (p x y).toReal = 0 := by
    intro y hy
    by_cases hpy : p x y = 0
    · simp [hpy]
    · exact False.elim (hy (hrow y hpy))
  simpa using (tsum_eq_sum hsupport)

/-- Two masses on distinct support points are determined by their
total mass and first moment. -/
private lemma twoMasses_eq_of_sum_mean_eq
    {u v pu pv qu qv : ℝ} (huv : u ≠ v)
    (hsum : pu + pv = qu + qv)
    (hmean : u * pu + v * pv = u * qu + v * qv) :
    pu = qu ∧ pv = qv := by
  have hsumDiff : (pu - qu) + (pv - qv) = 0 := by
    nlinarith [hsum]
  have hmeanDiff : u * (pu - qu) + v * (pv - qv) = 0 := by
    nlinarith [hmean]
  have hpu_zero : (u - v) * (pu - qu) = 0 := by
    -- Proof comment: subtracting the total-mass equation from the first-moment equation isolates
    -- the mass difference at `u`.
    calc
      (u - v) * (pu - qu)
          = (u * (pu - qu) + v * (pv - qv)) - v * ((pu - qu) + (pv - qv)) := by
              ring
      _ = 0 := by rw [hmeanDiff, hsumDiff]; ring
  have huvm : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hpu : pu = qu := by
    rcases mul_eq_zero.mp hpu_zero with hcoeff | hsub
    · exact False.elim (huvm hcoeff)
    · exact sub_eq_zero.mp hsub
  have hpv : pv = qv := by
    -- Proof comment: once one mass matches, the total-mass identity forces the other to match.
    nlinarith [hsum, hpu]
  exact ⟨hpu, hpv⟩

/-- Three masses on pairwise distinct support points are determined by
their total mass, first moment, and second moment. -/
private lemma threeMasses_eq_of_sum_mean_secondMoment_eq
    {u v w pu pv pw qu qv qw : ℝ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : pu + pv + pw = qu + qv + qw)
    (hmean : u * pu + v * pv + w * pw = u * qu + v * qv + w * qw)
    (hsq :
      u ^ (2 : ℕ) * pu + v ^ (2 : ℕ) * pv + w ^ (2 : ℕ) * pw =
        u ^ (2 : ℕ) * qu + v ^ (2 : ℕ) * qv + w ^ (2 : ℕ) * qw) :
    pu = qu ∧ pv = qv ∧ pw = qw := by
  have hsumDiff : (pu - qu) + (pv - qv) + (pw - qw) = 0 := by
    nlinarith [hsum]
  have hmeanDiff :
      u * (pu - qu) + v * (pv - qv) + w * (pw - qw) = 0 := by
    nlinarith [hmean]
  have hsqDiff :
      u ^ (2 : ℕ) * (pu - qu) + v ^ (2 : ℕ) * (pv - qv) + w ^ (2 : ℕ) * (pw - qw) = 0 := by
    nlinarith [hsq]
  have hpu_zero : ((u - v) * (u - w)) * (pu - qu) = 0 := by
    -- Proof comment: the quadratic isolator `(t - v) (t - w)` kills the `v` and `w` masses.
    calc
      ((u - v) * (u - w)) * (pu - qu)
          =
            (u ^ (2 : ℕ) * (pu - qu) + v ^ (2 : ℕ) * (pv - qv) + w ^ (2 : ℕ) * (pw - qw)) -
              (v + w) * (u * (pu - qu) + v * (pv - qv) + w * (pw - qw)) +
              (v * w) * ((pu - qu) + (pv - qv) + (pw - qw)) := by
                ring
      _ = 0 := by rw [hsqDiff, hmeanDiff, hsumDiff]; ring
  have hpu_coeff : ((u - v) * (u - w)) ≠ 0 := by
    exact mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr huw)
  have hpu : pu = qu := by
    rcases mul_eq_zero.mp hpu_zero with hcoeff | hsub
    · exact False.elim (hpu_coeff hcoeff)
    · exact sub_eq_zero.mp hsub
  have hpv_zero : ((v - u) * (v - w)) * (pv - qv) = 0 := by
    -- Proof comment: the same quadratic-isolator argument now isolates the `v` mass.
    calc
      ((v - u) * (v - w)) * (pv - qv)
          =
            (u ^ (2 : ℕ) * (pu - qu) + v ^ (2 : ℕ) * (pv - qv) + w ^ (2 : ℕ) * (pw - qw)) -
              (u + w) * (u * (pu - qu) + v * (pv - qv) + w * (pw - qw)) +
              (u * w) * ((pu - qu) + (pv - qv) + (pw - qw)) := by
                ring
      _ = 0 := by rw [hsqDiff, hmeanDiff, hsumDiff]; ring
  have hpv_coeff : ((v - u) * (v - w)) ≠ 0 := by
    exact mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr hvw)
  have hpv : pv = qv := by
    rcases mul_eq_zero.mp hpv_zero with hcoeff | hsub
    · exact False.elim (hpv_coeff hcoeff)
    · exact sub_eq_zero.mp hsub
  have hpw : pw = qw := by
    -- Proof comment: after matching the first two masses, the total mass identifies the last one.
    nlinarith [hsum, hpu, hpv]
  exact ⟨hpu, hpv, hpw⟩

/-- If both stochastic rows are supported on the singleton `{u}`,
then the two rows agree. -/
private lemma row_eq_of_singleton_support [Countable E]
    {p q : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p) (hq : IsStochasticMatrix q)
    {x u : E}
    (hpU : ∀ y : E, p x y ≠ 0 → y = u)
    (hqU : ∀ y : E, q x y ≠ 0 → y = u) :
    p x = q x := by
  classical
  have hpSupport : ∀ y : E, p x y ≠ 0 → y ∈ ({u} : Finset E) := by
    intro y hy
    simp [hpU y hy]
  have hqSupport : ∀ y : E, q x y ≠ 0 → y ∈ ({u} : Finset E) := by
    intro y hy
    simp [hqU y hy]
  have hpCollapse : ∑' y : E, (p x y).toReal = (p x u).toReal := by
    -- Proof comment: once the singleton support is fixed, the real row mass collapses to the
    -- lone surviving matrix entry.
    simpa using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u} : Finset E) hpSupport
        fun _ ↦ (1 : ℝ))
  have hqCollapse : ∑' y : E, (q x y).toReal = (q x u).toReal := by
    -- Proof comment: the same singleton collapse applies to the comparison row.
    simpa using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u} : Finset E) hqSupport
        fun _ ↦ (1 : ℝ))
  have hpu : (p x u).toReal = 1 := by
    calc
      (p x u).toReal = ∑' y : E, (p x y).toReal := hpCollapse.symm
      _ = 1 := hp.tsum_toReal_eq_one x
  have hqu : (q x u).toReal = 1 := by
    calc
      (q x u).toReal = ∑' y : E, (q x y).toReal := hqCollapse.symm
      _ = 1 := hq.tsum_toReal_eq_one x
  funext y
  by_cases hy : y = u
  · cases hy
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x u)
        (hq.entry_ne_top x u)).mp (hpu.trans hqu.symm)
  · have hpy : p x y = 0 := by
      by_contra hpy
      exact hy (hpU y hpy)
    have hqy : q x y = 0 := by
      by_contra hqy
      exact hy (hqU y hqy)
    simp [hpy, hqy]

/-- On two distinct support points, equality of total mass and first
moment determines the row uniquely. -/
private lemma row_eq_of_pair_support_of_mean_eq [Countable E]
    {φ : E → ℝ} {p q : E → E → ℝ≥0∞} {x u v : E}
    (huv : u ≠ v) (hφuv : φ u ≠ φ v)
    (hp : IsStochasticMatrix p) (hq : IsStochasticMatrix q)
    (hpUv : ∀ y : E, p x y ≠ 0 → y = u ∨ y = v)
    (hqUv : ∀ y : E, q x y ≠ 0 → y = u ∨ y = v)
    (hmean : ∑' y : E, φ y * (p x y).toReal = ∑' y : E, φ y * (q x y).toReal) :
    p x = q x := by
  classical
  let pu : ℝ := (p x u).toReal
  let pv : ℝ := (p x v).toReal
  let qu : ℝ := (q x u).toReal
  let qv : ℝ := (q x v).toReal
  have hpSupport : ∀ y : E, p x y ≠ 0 → y ∈ ({u, v} : Finset E) := by
    intro y hy
    rcases hpUv y hy with rfl | rfl <;> simp [huv]
  have hqSupport : ∀ y : E, q x y ≠ 0 → y ∈ ({u, v} : Finset E) := by
    intro y hy
    rcases hqUv y hy with rfl | rfl <;> simp [huv]
  have hpCollapse : ∑' y : E, (p x y).toReal = pu + pv := by
    -- Proof comment: after fixing the pair support, the total real row mass is the sum of the
    -- two surviving entries.
    simpa [pu, pv, huv, add_comm, add_left_comm, add_assoc] using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u, v} : Finset E) hpSupport
        fun _ ↦ (1 : ℝ))
  have hqCollapse : ∑' y : E, (q x y).toReal = qu + qv := by
    -- Proof comment: the comparison row collapses to the same two support coordinates.
    simpa [qu, qv, huv, add_comm, add_left_comm, add_assoc] using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u, v} : Finset E) hqSupport
        fun _ ↦ (1 : ℝ))
  have hpSum : pu + pv = 1 := by
    calc
      pu + pv = ∑' y : E, (p x y).toReal := hpCollapse.symm
      _ = 1 := hp.tsum_toReal_eq_one x
  have hqSum : qu + qv = 1 := by
    calc
      qu + qv = ∑' y : E, (q x y).toReal := hqCollapse.symm
      _ = 1 := hq.tsum_toReal_eq_one x
  have hpMeanCollapse : ∑' y : E, φ y * (p x y).toReal = φ u * pu + φ v * pv := by
    -- Proof comment: the first moment also collapses to the two surviving support points.
    simpa [pu, pv, huv, add_comm, add_left_comm, add_assoc] using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u, v} : Finset E) hpSupport φ)
  have hqMeanCollapse : ∑' y : E, φ y * (q x y).toReal = φ u * qu + φ v * qv := by
    -- Proof comment: the same finite-support collapse gives the comparison first moment.
    simpa [qu, qv, huv, add_comm, add_left_comm, add_assoc] using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u, v} : Finset E) hqSupport φ)
  have hsum : pu + pv = qu + qv := by
    nlinarith [hpSum, hqSum]
  have hmean' : φ u * pu + φ v * pv = φ u * qu + φ v * qv := by
    calc
      φ u * pu + φ v * pv = ∑' y : E, φ y * (p x y).toReal := hpMeanCollapse.symm
      _ = ∑' y : E, φ y * (q x y).toReal := hmean
      _ = φ u * qu + φ v * qv := hqMeanCollapse
  rcases twoMasses_eq_of_sum_mean_eq hφuv hsum hmean' with ⟨hpu, hpv⟩
  funext y
  by_cases hyu : y = u
  · cases hyu
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x u)
        (hq.entry_ne_top x u)).mp hpu
  by_cases hyv : y = v
  · cases hyv
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x v)
        (hq.entry_ne_top x v)).mp hpv
  · have hpy : p x y = 0 := by
      by_contra hpy
      rcases hpUv y hpy with hy | hy
      · exact hyu hy
      · exact hyv hy
    have hqy : q x y = 0 := by
      by_contra hqy
      rcases hqUv y hqy with hy | hy
      · exact hyu hy
      · exact hyv hy
    simp [hpy, hqy]

/-- On three pairwise distinct support points, equality of total mass,
first moment, and second moment determines the row uniquely. -/
private lemma row_eq_of_triple_support_of_mean_sq_eq [Countable E]
    {φ : E → ℝ} {p q : E → E → ℝ≥0∞} {x u v w : E}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hφuv : φ u ≠ φ v) (hφuw : φ u ≠ φ w) (hφvw : φ v ≠ φ w)
    (hp : IsStochasticMatrix p) (hq : IsStochasticMatrix q)
    (hpUvw : ∀ y : E, p x y ≠ 0 → y = u ∨ y = v ∨ y = w)
    (hqUvw : ∀ y : E, q x y ≠ 0 → y = u ∨ y = v ∨ y = w)
    (hmean : ∑' y : E, φ y * (p x y).toReal = ∑' y : E, φ y * (q x y).toReal)
    (hsq : ∑' y : E, (φ y) ^ (2 : ℕ) * (p x y).toReal =
      ∑' y : E, (φ y) ^ (2 : ℕ) * (q x y).toReal) :
    p x = q x := by
  classical
  let pu : ℝ := (p x u).toReal
  let pv : ℝ := (p x v).toReal
  let pw : ℝ := (p x w).toReal
  let qu : ℝ := (q x u).toReal
  let qv : ℝ := (q x v).toReal
  let qw : ℝ := (q x w).toReal
  have hpSupport : ∀ y : E, p x y ≠ 0 → y ∈ ({u, v, w} : Finset E) := by
    intro y hy
    rcases hpUvw y hy with rfl | rfl | rfl <;> simp [huv, huw, hvw]
  have hqSupport : ∀ y : E, q x y ≠ 0 → y ∈ ({u, v, w} : Finset E) := by
    intro y hy
    rcases hqUvw y hy with rfl | rfl | rfl <;> simp [huv, huw, hvw]
  have hpCollapse : ∑' y : E, (p x y).toReal = pu + pv + pw := by
    -- Proof comment: with a duplicate-free triple support, the row sum collapses to three masses.
    simpa [pu, pv, pw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u, v, w} : Finset E)
        hpSupport fun _ ↦ (1 : ℝ))
  have hqCollapse : ∑' y : E, (q x y).toReal = qu + qv + qw := by
    -- Proof comment: the comparison row collapses to the same triple of coordinates.
    simpa [qu, qv, qw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u, v, w} : Finset E)
        hqSupport fun _ ↦ (1 : ℝ))
  have hpSum : pu + pv + pw = 1 := by
    calc
      pu + pv + pw = ∑' y : E, (p x y).toReal := hpCollapse.symm
      _ = 1 := hp.tsum_toReal_eq_one x
  have hqSum : qu + qv + qw = 1 := by
    calc
      qu + qv + qw = ∑' y : E, (q x y).toReal := hqCollapse.symm
      _ = 1 := hq.tsum_toReal_eq_one x
  have hpMeanCollapse : ∑' y : E, φ y * (p x y).toReal = φ u * pu + φ v * pv + φ w * pw := by
    -- Proof comment: the first moment collapses to the same three explicit masses.
    simpa [pu, pv, pw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u, v, w} : Finset E)
        hpSupport φ)
  have hqMeanCollapse : ∑' y : E, φ y * (q x y).toReal = φ u * qu + φ v * qv + φ w * qw := by
    -- Proof comment: the comparison first moment uses the same finite support normal form.
    simpa [qu, qv, qw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u, v, w} : Finset E)
        hqSupport φ)
  have hpSqCollapse :
      ∑' y : E, (φ y) ^ (2 : ℕ) * (p x y).toReal =
        (φ u) ^ (2 : ℕ) * pu + (φ v) ^ (2 : ℕ) * pv + (φ w) ^ (2 : ℕ) * pw := by
    -- Proof comment: the second moment collapses to the three squared support values.
    simpa [pu, pv, pw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := p) (x := x) ({u, v, w} : Finset E)
        hpSupport fun y ↦ (φ y) ^ (2 : ℕ))
  have hqSqCollapse :
      ∑' y : E, (φ y) ^ (2 : ℕ) * (q x y).toReal =
        (φ u) ^ (2 : ℕ) * qu + (φ v) ^ (2 : ℕ) * qv + (φ w) ^ (2 : ℕ) * qw := by
    -- Proof comment: the comparison second moment uses the same explicit three-mass form.
    simpa [qu, qv, qw, huv, huw, hvw, add_assoc, add_comm, add_left_comm] using
      (rowWeightedTsum_eq_of_support_in_finset (p := q) (x := x) ({u, v, w} : Finset E)
        hqSupport fun y ↦ (φ y) ^ (2 : ℕ))
  have hsum : pu + pv + pw = qu + qv + qw := by
    nlinarith [hpSum, hqSum]
  have hmean' : φ u * pu + φ v * pv + φ w * pw = φ u * qu + φ v * qv + φ w * qw := by
    calc
      φ u * pu + φ v * pv + φ w * pw = ∑' y : E, φ y * (p x y).toReal := hpMeanCollapse.symm
      _ = ∑' y : E, φ y * (q x y).toReal := hmean
      _ = φ u * qu + φ v * qv + φ w * qw := hqMeanCollapse
  have hsq' :
      (φ u) ^ (2 : ℕ) * pu + (φ v) ^ (2 : ℕ) * pv + (φ w) ^ (2 : ℕ) * pw =
        (φ u) ^ (2 : ℕ) * qu + (φ v) ^ (2 : ℕ) * qv + (φ w) ^ (2 : ℕ) * qw := by
    calc
      (φ u) ^ (2 : ℕ) * pu + (φ v) ^ (2 : ℕ) * pv + (φ w) ^ (2 : ℕ) * pw =
          ∑' y : E, (φ y) ^ (2 : ℕ) * (p x y).toReal := hpSqCollapse.symm
      _ = ∑' y : E, (φ y) ^ (2 : ℕ) * (q x y).toReal := hsq
      _ =
          (φ u) ^ (2 : ℕ) * qu + (φ v) ^ (2 : ℕ) * qv + (φ w) ^ (2 : ℕ) * qw := hqSqCollapse
  rcases threeMasses_eq_of_sum_mean_secondMoment_eq hφuv hφuw hφvw hsum hmean' hsq' with
    ⟨hpu, hpv, hpw⟩
  funext y
  by_cases hyu : y = u
  · cases hyu
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x u)
        (hq.entry_ne_top x u)).mp hpu
  by_cases hyv : y = v
  · cases hyv
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x v)
        (hq.entry_ne_top x v)).mp hpv
  by_cases hyw : y = w
  · cases hyw
    exact
      (ENNReal.toReal_eq_toReal_iff' (hp.entry_ne_top x w)
        (hq.entry_ne_top x w)).mp hpw
  · have hpy : p x y = 0 := by
      by_contra hpy
      rcases hpUvw y hpy with hy | hy | hy
      · exact hyu hy
      · exact hyv hy
      · exact hyw hy
    have hqy : q x y = 0 := by
      by_contra hqy
      rcases hqUvw y hqy with hy | hy | hy
      · exact hyu hy
      · exact hyv hy
      · exact hyw hy
    simp [hpy, hqy]

/-- On a common support of size at most three, equality of total mass,
first moment, and second moment for an injective observable determines the whole row. -/
theorem row_eq_of_threePointSupport_of_moments_eq [Countable E]
    {φ : E → ℝ} (hφ : Function.Injective φ)
    {p q : E → E → ℝ≥0∞} (hp : IsStochasticMatrix p) (hq : IsStochasticMatrix q)
    {x a b c : E}
    (hpAx : ∀ y : E, p x y ≠ 0 → y = a ∨ y = b ∨ y = c)
    (hqAx : ∀ y : E, q x y ≠ 0 → y = a ∨ y = b ∨ y = c)
    (hmean : ∑' y : E, φ y * (p x y).toReal = ∑' y : E, φ y * (q x y).toReal)
    (hsq : ∑' y : E, (φ y) ^ (2 : ℕ) * (p x y).toReal =
      ∑' y : E, (φ y) ^ (2 : ℕ) * (q x y).toReal) :
    p x = q x := by
  -- Route correction: split the duplicate-labelled support triple before any finite-support
  -- collapse, then call the fixed singleton/pair/triple reconstruction lemmas.
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      have hpSingleton : ∀ y : E, p x y ≠ 0 → y = a := by
        intro y hy
        rcases hpAx y hy with hy | hy | hy <;> simpa using hy
      have hqSingleton : ∀ y : E, q x y ≠ 0 → y = a := by
        intro y hy
        rcases hqAx y hy with hy | hy | hy <;> simpa using hy
      -- Proof comment: when all three labels coincide, both rows are forced onto the same
      -- singleton support.
      exact row_eq_of_singleton_support hp hq hpSingleton hqSingleton
    · have hφac : φ a ≠ φ c := by
        intro hEq
        exact hac (hφ hEq)
      have hpPair : ∀ y : E, p x y ≠ 0 → y = a ∨ y = c := by
        intro y hy
        rcases hpAx y hy with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inl hy
        · exact Or.inr hy
      have hqPair : ∀ y : E, q x y ≠ 0 → y = a ∨ y = c := by
        intro y hy
        rcases hqAx y hy with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inl hy
        · exact Or.inr hy
      -- Proof comment: once `a = b` but `c` stays distinct, only the pair `{a, c}` remains.
      exact row_eq_of_pair_support_of_mean_eq hac hφac hp hq hpPair hqPair hmean
  · by_cases hac : a = c
    · subst c
      have hφab : φ a ≠ φ b := by
        intro hEq
        exact hab (hφ hEq)
      have hpPair : ∀ y : E, p x y ≠ 0 → y = a ∨ y = b := by
        intro y hy
        rcases hpAx y hy with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inr hy
        · exact Or.inl hy
      have hqPair : ∀ y : E, q x y ≠ 0 → y = a ∨ y = b := by
        intro y hy
        rcases hqAx y hy with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inr hy
        · exact Or.inl hy
      -- Proof comment: when `a = c` and `a ≠ b`, the common support reduces to `{a, b}`.
      exact row_eq_of_pair_support_of_mean_eq hab hφab hp hq hpPair hqPair hmean
    · by_cases hbc : b = c
      · have hφab : φ a ≠ φ b := by
          intro hEq
          exact hab (hφ hEq)
        have hpPair : ∀ y : E, p x y ≠ 0 → y = a ∨ y = b := by
          intro y hy
          rcases hpAx y hy with hy | hy | hy
          · exact Or.inl hy
          · exact Or.inr hy
          · exact Or.inr (hy.trans hbc.symm)
        have hqPair : ∀ y : E, q x y ≠ 0 → y = a ∨ y = b := by
          intro y hy
          rcases hqAx y hy with hy | hy | hy
          · exact Or.inl hy
          · exact Or.inr hy
          · exact Or.inr (hy.trans hbc.symm)
        -- Proof comment: when `b = c` and `a` stays distinct, the support is again a pair.
        exact row_eq_of_pair_support_of_mean_eq hab hφab hp hq hpPair hqPair hmean
      · have hφab : φ a ≠ φ b := by
          intro hEq
          exact hab (hφ hEq)
        have hφac : φ a ≠ φ c := by
          intro hEq
          exact hac (hφ hEq)
        have hφbc : φ b ≠ φ c := by
          intro hEq
          exact hbc (hφ hEq)
        -- Proof comment: in the genuine three-point case, the fixed triple-support lemma
        -- reconstructs all three masses from total mass, mean, and second moment.
        exact
          row_eq_of_triple_support_of_mean_sq_eq hab hac hbc hφab hφac hφbc hp hq hpAx hqAx
          hmean hsq

end ProbabilityTheory
