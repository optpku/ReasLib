/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.ModEq
public import ReasLib.Probability.Kernel.Reachability
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Periods of irreducible Markov kernels

For a discrete Markov kernel irreducible with respect to counting measure,
all states have the same positive period. For each ordered pair of states,
the positive transition times eventually form a single residue class modulo
that period, and residues along a cycle sum to zero modulo the period.
Aperiodicity makes every sufficiently long transition positive. A single
positive self-loop suffices for aperiodicity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]

/-- `HasEventualPeriodResidue κ x y L` means that the times `n * statePeriod κ x + L`
have positive singleton transition mass from `x` to `y` for all sufficiently large `n`.
If the state period is zero, the progression is constantly `L`. -/
@[expose] def HasEventualPeriodResidue (κ : Kernel E E) (x y : E) (L : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, n * statePeriod κ x + L ∈ positiveTransitionStepSet κ x y

-- Proof sketch: this is just the definition of `HasEventualPeriodResidue`.
/-- An eventual period residue is characterized by a threshold beyond which every term
of its progression belongs to `positiveTransitionStepSet κ x y`. -/
theorem hasEventualPeriodResidue_iff [DiscreteMeasurableSpace E]
    (κ : Kernel E E) (x y : E) (L : ℕ) :
    HasEventualPeriodResidue κ x y L ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, n * statePeriod κ x + L ∈ positiveTransitionStepSet κ x y := by
  -- Proof comment: this theorem is only the definition of `HasEventualPeriodResidue`.
  rfl

section

variable [DiscreteMeasurableSpace E]
variable (κ : Kernel E E) [hMarkov : IsMarkovKernel κ]
variable [Kernel.IsIrreducible (Measure.count : Measure E) κ]

/-- Some one-step transition from `x` has positive singleton mass. -/
private theorem exists_one_mem_positiveTransitionStepSet (x : E) :
    ∃ y : E, 1 ∈ positiveTransitionStepSet κ x y := by
  classical
  have hCount : Countable E := Kernel.countable_of_count_irreducible κ
  let mass : E → ℝ≥0∞ := fun y ↦ κ x ({y} : Set E)
  have hmass : ∑' y : E, mass y = 1 := by
    -- Proof comment: on a countable discrete space, the row mass is the sum of its singleton
    -- masses, and Markov kernels give total mass `1`.
    have hcount :
        ∫⁻ y, (1 : ℝ≥0∞) ∂(κ x) = ∑' y : E, mass y := by
      rw [← tsum_univ mass]
      simpa only [Measure.restrict_univ, one_mul, mass] using
        (MeasureTheory.lintegral_countable (μ := κ x) (fun _ ↦ (1 : ℝ≥0∞))
          (Set.countable_univ_iff.mpr hCount))
    calc
      ∑' y : E, mass y = ∫⁻ y, (1 : ℝ≥0∞) ∂(κ x) := by
        exact hcount.symm
      _ = (κ x) Set.univ := by simp
      _ = 1 := by
        exact (hMarkov.isProbabilityMeasure x).measure_univ
  by_contra hnone
  have hzero : ∀ y : E, mass y = 0 := by
    intro y
    by_contra hy
    have hy_pos : 0 < mass y := bot_lt_iff_ne_bot.mpr hy
    exact hnone ⟨y, by simpa [pow_one, mem_positiveTransitionStepSet_iff] using hy_pos⟩
  have hmass_zero : ∑' y : E, mass y = 0 := by
    simp [hzero]
  exact one_ne_zero (hmass.symm.trans hmass_zero)

/-- Irreducibility gives a positive self-return time at every state. -/
private theorem exists_pos_mem_positiveTransitionStepSet_self (x : E) :
    ∃ n : ℕ, 0 < n ∧ n ∈ positiveTransitionStepSet κ x x := by
  rcases exists_one_mem_positiveTransitionStepSet (κ := κ) x with ⟨y, hxy⟩
  rcases exists_mem_positiveTransitionStepSet κ y x with ⟨n, hyx⟩
  -- Proof comment: follow one positive step out of `x` by any positive path back to `x`.
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  simpa [Nat.add_comm] using
    (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := x) hxy hyx)

/-- Under irreducibility every state period is positive. -/
private theorem one_le_statePeriod (x : E) :
    1 ≤ statePeriod κ x := by
  let S : Set ℕ := {d : ℕ | ∀ n ∈ positiveTransitionStepSet κ x x, d ∣ n}
  rcases exists_pos_mem_positiveTransitionStepSet_self (κ := κ) x with ⟨n, hn_pos, hn⟩
  have hS_bddAbove : BddAbove S := by
    refine ⟨n, ?_⟩
    intro d hd
    exact Nat.le_of_dvd hn_pos (hd n hn)
  have hone_mem : 1 ∈ S := by
    intro m hm
    exact one_dvd m
  -- Proof comment: `1` is always a common divisor, while any positive return time bounds all
  -- common divisors from above.
  exact by
    rw [statePeriod]
    exact le_csSup hS_bddAbove hone_mem

omit hMarkov in
/-- For a discrete kernel irreducible with respect to counting measure, the period at `x`
divides the period at `y`. -/
private theorem statePeriod_dvd_statePeriod_of_irreducible (x y : E) :
    statePeriod κ x ∣ statePeriod κ y := by
  rcases exists_mem_positiveTransitionStepSet κ x y with ⟨m, hxy⟩
  rcases exists_mem_positiveTransitionStepSet κ y x with ⟨n, hyx⟩
  rcases eventually_mul_statePeriod_mem_positiveTransitionStepSet κ y with ⟨n₀, hn₀⟩
  let dx := statePeriod κ x
  let dy := statePeriod κ y
  have hyy₀ : n₀ * dy ∈ positiveTransitionStepSet κ y y := by
    simpa [dy] using hn₀ le_rfl
  have hyy₁ : (n₀ + 1) * dy ∈ positiveTransitionStepSet κ y y := by
    simpa [dy] using hn₀ (Nat.le_succ n₀)
  have hxy₀ : m + n₀ * dy ∈ positiveTransitionStepSet κ x y := by
    simpa [dy, Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := y) hxy hyy₀)
  have hxy₁ : m + (n₀ + 1) * dy ∈ positiveTransitionStepSet κ x y := by
    simpa [dy, Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := y) hxy hyy₁)
  have hxx₀ : m + n₀ * dy + n ∈ positiveTransitionStepSet κ x x := by
    simpa [Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := x) hxy₀ hyx)
  have hxx₁ : m + (n₀ + 1) * dy + n ∈ positiveTransitionStepSet κ x x := by
    simpa [Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := x) hxy₁ hyx)
  have hdx₀ : dx ∣ m + n₀ * dy + n := by
    simpa [dx] using statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hxx₀
  have hdx₁ : dx ∣ m + (n₀ + 1) * dy + n := by
    simpa [dx] using statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hxx₁
  have hdx₁' : dx ∣ (m + n₀ * dy + n) + dy := by
    -- Proof comment: the two composed return times differ by exactly one period at `y`.
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdx₁
  have hsum : dx ∣ dy + (m + n₀ * dy + n) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdx₁'
  have hsub : dx ∣ (dy + (m + n₀ * dy + n)) - (m + n₀ * dy + n) := Nat.dvd_sub hsum hdx₀
  have hsub_eq : (dy + (m + n₀ * dy + n)) - (m + n₀ * dy + n) = dy := by
    omega
  simpa [hsub_eq] using hsub

-- Proof sketch: choose connecting times in `positiveTransitionStepSet κ x y` and
-- `positiveTransitionStepSet κ y x`, compose them with large return multiples at `x` and `y`, and
-- deduce that each period divides the other.
include hMarkov in
/-- All states have the same period for a discrete Markov kernel irreducible with respect to
counting measure. -/
theorem statePeriod_eq (x y : E) :
    statePeriod κ x = statePeriod κ y := by
  have hxy : statePeriod κ x ∣ statePeriod κ y :=
    statePeriod_dvd_statePeriod_of_irreducible (κ := κ) x y
  have hyx : statePeriod κ y ∣ statePeriod κ x :=
    statePeriod_dvd_statePeriod_of_irreducible (κ := κ) y x
  -- Proof comment: The divisibility argument is symmetric in `x` and `y`.
  exact Nat.dvd_antisymm hxy hyx

-- Proof sketch: pick one time `m ∈ positiveTransitionStepSet κ x y` from irreducibility, divide
-- `m` by the common period, and compose with sufficiently large return multiples at `x` to see
-- that one residue class modulo `statePeriod κ x` eventually lies in
-- `positiveTransitionStepSet κ x y`.
/-- For a discrete Markov kernel irreducible with respect to counting measure, each ordered
pair `(x, y)` admits a residue below the common period whose progression eventually consists
of positive-probability transition times. -/
theorem exists_eventual_period_residue (x y : E) :
    ∃ Lxy : ℕ, Lxy < statePeriod κ x ∧ HasEventualPeriodResidue κ x y Lxy := by
  rcases exists_mem_positiveTransitionStepSet κ x y with ⟨m, hxy⟩
  rcases eventually_mul_statePeriod_mem_positiveTransitionStepSet κ x with ⟨n₀, hn₀⟩
  let d := statePeriod κ x
  let q := m / d
  let r := m % d
  have hd_pos : 0 < d := by
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_statePeriod (κ := κ) x)
  refine ⟨r, by simpa [r, d] using Nat.mod_lt m hd_pos, ?_⟩
  refine ⟨n₀ + q, ?_⟩
  intro n hn
  have hq_le_n : q ≤ n := by
    exact le_trans (Nat.le_add_left q n₀) hn
  have hlarge : n₀ ≤ n - q := by
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn)
  have hxx : (n - q) * d ∈ positiveTransitionStepSet κ x x := by
    simpa [d] using hn₀ hlarge
  have hxy' : (n - q) * d + m ∈ positiveTransitionStepSet κ x y := by
    simpa [Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := x) (z := y) hxx hxy)
  -- Proof comment: Euclidean division rewrites the shifted time into the target residue class.
  have hm : m = q * d + r := by
    simpa [q, r, Nat.mul_comm] using (Nat.div_add_mod m d).symm
  have hrewrite : (n - q) * d + m = n * d + r := by
    rw [hm]
    rw [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hq_le_n]
  change n * d + r ∈ positiveTransitionStepSet κ x y
  rwa [← hrewrite]

-- Proof sketch: if two residues in `{0, ..., statePeriod κ x - 1}` both occur eventually in
-- `positiveTransitionStepSet κ x y`, compose them with an eventual return class from
-- `positiveTransitionStepSet κ y x` and use divisibility by the period to force the two residues
-- to be equal.
/-- For a discrete Markov kernel irreducible with respect to counting measure, two eventual
period residues for the same ordered pair are equal if both are below the starting state period. -/
theorem eventual_period_residue_unique
    {x y : E} {L L' : ℕ}
    (hL_lt : L < statePeriod κ x)
    (hL'_lt : L' < statePeriod κ x)
    (hL : HasEventualPeriodResidue κ x y L)
    (hL' : HasEventualPeriodResidue κ x y L') :
    L = L' := by
  rcases exists_eventual_period_residue (κ := κ) y x with ⟨Lyx, _, hLyx⟩
  rcases hL with ⟨nL, hnL⟩
  rcases hL' with ⟨nL', hnL'⟩
  rcases hLyx with ⟨nLyx, hnLyx⟩
  let d := statePeriod κ x
  let N := max (max nL nL') nLyx
  have hN_L : nL ≤ N := by
    exact le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hN_L' : nL' ≤ N := by
    exact le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN_yx : nLyx ≤ N := by
    exact Nat.le_max_right _ _
  have hperiod_y : statePeriod κ y = d := by
    simpa [d] using statePeriod_eq (κ := κ) y x
  have hxyL : N * d + L ∈ positiveTransitionStepSet κ x y := by
    -- Proof comment: evaluate the eventual `L`-residue at the common threshold `N`.
    simpa [d] using hnL N hN_L
  have hxyL' : N * d + L' ∈ positiveTransitionStepSet κ x y := by
    -- Proof comment: the second candidate residue also occurs at the same common threshold.
    simpa [d] using hnL' N hN_L'
  have hyx : N * d + Lyx ∈ positiveTransitionStepSet κ y x := by
    -- Proof comment: rewrite the backward residue to the common modulus `d`.
    simpa only [hperiod_y] using hnLyx N hN_yx
  have hxxL : (N * d + L) + (N * d + Lyx) ∈ positiveTransitionStepSet κ x x := by
    -- Proof comment: composing the forward and backward times yields a return time to `x`.
    exact
      positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := x) hxyL hyx
  have hxxL' : (N * d + L') + (N * d + Lyx) ∈ positiveTransitionStepSet κ x x := by
    -- Proof comment: the same composition works for the second candidate residue.
    exact
      positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := x) hxyL' hyx
  have hLLyx : Nat.ModEq d (L + Lyx) 0 := by
    have hdvd₀ :
        d ∣ (N * d + L) + (N * d + Lyx) := by
      simpa [d] using statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hxxL
    have hdvd :
        d ∣ (L + Lyx) + (N * d + N * d) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdvd₀
    have hmul : d ∣ N * d + N * d := by
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_refl d) N)
        (dvd_mul_of_dvd_right (dvd_refl d) N)
    -- Proof comment: removing the common multiple of `d` leaves only the residue sum.
    apply Nat.modEq_zero_iff_dvd.mpr
    have hsub : d ∣ ((L + Lyx) + (N * d + N * d)) - (N * d + N * d) := Nat.dvd_sub hdvd hmul
    have hsub_eq : ((L + Lyx) + (N * d + N * d)) - (N * d + N * d) = L + Lyx := by
      omega
    simpa [hsub_eq] using hsub
  have hL'Lyx : Nat.ModEq d (L' + Lyx) 0 := by
    have hdvd₀ :
        d ∣ (N * d + L') + (N * d + Lyx) := by
      simpa [d] using statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hxxL'
    have hdvd :
        d ∣ (L' + Lyx) + (N * d + N * d) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdvd₀
    have hmul : d ∣ N * d + N * d := by
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_refl d) N)
        (dvd_mul_of_dvd_right (dvd_refl d) N)
    -- Proof comment: the second composed return time yields the same modular reduction.
    apply Nat.modEq_zero_iff_dvd.mpr
    have hsub : d ∣ ((L' + Lyx) + (N * d + N * d)) - (N * d + N * d) := Nat.dvd_sub hdvd hmul
    have hsub_eq : ((L' + Lyx) + (N * d + N * d)) - (N * d + N * d) = L' + Lyx := by
      omega
    simpa [hsub_eq] using hsub
  have hmod : Nat.ModEq d L L' := by
    -- Proof comment: cancel the shared backward residue `Lyx` from the two modular identities.
    exact Nat.ModEq.add_right_cancel' Lyx (hLLyx.trans hL'Lyx.symm)
  exact hmod.eq_of_lt_of_lt hL_lt hL'_lt

-- Proof sketch: combine eventual representatives for `(x,y)`, `(y,z)`, and `(z,x)` using kernel
-- composition; the resulting large return times from `x` to itself are divisible by the common
-- period, so the sum of the three residues is `0` modulo that period.
/-- For a discrete Markov kernel irreducible with respect to counting measure, the eventual
residues below the respective state periods around `x → y → z → x` sum to zero modulo the common
period. -/
theorem eventual_period_residue_cocycle
    {x y z : E} {Lxy Lyz Lzx : ℕ}
    (hxy_lt : Lxy < statePeriod κ x)
    (hyz_lt : Lyz < statePeriod κ y)
    (hzx_lt : Lzx < statePeriod κ z)
    (hxy : HasEventualPeriodResidue κ x y Lxy)
    (hyz : HasEventualPeriodResidue κ y z Lyz)
    (hzx : HasEventualPeriodResidue κ z x Lzx) :
    Nat.ModEq (statePeriod κ x) (Lxy + Lyz + Lzx) 0 := by
  clear hxy_lt hyz_lt hzx_lt
  rcases hxy with ⟨nxy, hnxy⟩
  rcases hyz with ⟨nyz, hnyz⟩
  rcases hzx with ⟨nzx, hnzx⟩
  let d := statePeriod κ x
  let N := max (max nxy nyz) nzx
  have hN_xy : nxy ≤ N := by
    exact le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hN_yz : nyz ≤ N := by
    exact le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN_zx : nzx ≤ N := by
    exact Nat.le_max_right _ _
  have hperiod_y : statePeriod κ y = d := by
    simpa [d] using statePeriod_eq (κ := κ) y x
  have hperiod_z : statePeriod κ z = d := by
    simpa [d] using statePeriod_eq (κ := κ) z x
  have hxyN : N * d + Lxy ∈ positiveTransitionStepSet κ x y := by
    -- Proof comment: evaluate the `(x,y)` eventual residue at the common threshold.
    simpa [d] using hnxy N hN_xy
  have hyzN : N * d + Lyz ∈ positiveTransitionStepSet κ y z := by
    -- Proof comment: rewrite the `(y,z)` residue to the common period `d`.
    simpa only [hperiod_y] using hnyz N hN_yz
  have hzxN : N * d + Lzx ∈ positiveTransitionStepSet κ z x := by
    -- Proof comment: rewrite the `(z,x)` residue to the same common period.
    simpa only [hperiod_z] using hnzx N hN_zx
  have hxz : (N * d + Lxy) + (N * d + Lyz) ∈ positiveTransitionStepSet κ x z := by
    -- Proof comment: first compose the `(x,y)` and `(y,z)` transition times.
    exact positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := y) (z := z) hxyN hyzN
  have hxx :
      ((N * d + Lxy) + (N * d + Lyz)) + (N * d + Lzx) ∈ positiveTransitionStepSet κ x x := by
    -- Proof comment: composing once more closes the loop and returns to `x`.
    simpa [Nat.add_assoc] using
      (positiveTransitionStepSet_add_mem (κ := κ) (x := x) (y := z) (z := x) hxz hzxN)
  have hreturn :
      Nat.ModEq d (Lxy + Lyz + Lzx) 0 := by
    have hdvd₀ :
        d ∣ ((N * d + Lxy) + (N * d + Lyz)) + (N * d + Lzx) := by
      simpa [d] using statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hxx
    have hdvd :
        d ∣ (Lxy + Lyz + Lzx) + (N * d + (N * d + N * d)) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdvd₀
    have hmul : d ∣ N * d + (N * d + N * d) := by
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_refl d) N)
        (dvd_add
          (dvd_mul_of_dvd_right (dvd_refl d) N)
          (dvd_mul_of_dvd_right (dvd_refl d) N))
    -- Proof comment: discarding the common multiple of `d` leaves the cocycle residue relation.
    apply Nat.modEq_zero_iff_dvd.mpr
    have hsub :
        d ∣ ((Lxy + Lyz + Lzx) + (N * d + (N * d + N * d))) - (N * d + (N * d + N * d)) :=
      Nat.dvd_sub hdvd hmul
    have hsub_eq :
        ((Lxy + Lyz + Lzx) + (N * d + (N * d + N * d))) - (N * d + (N * d + N * d)) =
          Lxy + Lyz + Lzx := by
      omega
    simpa [hsub_eq] using hsub
  exact hreturn

/-- For an aperiodic discrete Markov kernel irreducible with respect to counting measure,
the transition mass between any two states is positive at every sufficiently large time. -/
theorem eventually_pos_transition_of_aperiodic (haperiodic : IsAperiodic κ) (x y : E) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (κ ^ n) x ({y} : Set E) := by
  obtain ⟨L, hL, hresidue⟩ := exists_eventual_period_residue κ x y
  have hperiod : statePeriod κ x = 1 := haperiodic x
  have hLzero : L = 0 := Nat.lt_one_iff.mp (hperiod ▸ hL)
  obtain ⟨N, hN⟩ := (hasEventualPeriodResidue_iff κ x y L).1 hresidue
  exact ⟨N, fun n hn ↦ by
    simpa [hperiod, hLzero, mem_positiveTransitionStepSet_iff] using hN n hn⟩

end

/-- A discrete Markov kernel irreducible with respect to counting measure is aperiodic
if it has a positive one-step self-loop at some state. -/
theorem isAperiodic_of_irreducible_existsPositiveSelfLoop
    [DiscreteMeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ]
    [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    (hloop : ∃ x : E, 0 < κ x ({x} : Set E)) :
    IsAperiodic κ := by
  rw [isAperiodic_iff_hasPeriod_one]
  rcases hloop with ⟨x, hx⟩
  have hself : 1 ∈ positiveTransitionStepSet κ x x := by
    -- Proof comment: a positive one-step self-loop is exactly membership of time `1` in the
    -- positive transition-step set.
    rw [mem_positiveTransitionStepSet_iff]
    simpa [pow_one] using hx
  have hx_period : statePeriod κ x = 1 := by
    -- Proof comment: the state period must divide the positive return time `1`.
    exact Nat.eq_one_of_dvd_one <|
      statePeriod_dvd_of_mem_positiveTransitionStepSet κ x hself
  intro y
  -- Proof comment: irreducibility identifies all state periods, so period `1` propagates to every
  -- state.
  simpa [hx_period] using (statePeriod_eq (κ := κ) x y).symm

end ProbabilityTheory
