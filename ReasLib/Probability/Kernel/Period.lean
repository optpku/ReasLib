/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Periods of discrete-state transitions

The period of a state is the greatest common divisor of the times at which its
return probability is positive. The convention gives period zero if no strictly
positive time permits a return. A kernel has period `d` if all states have that
period and is aperiodic if that common period is one.

Positive transition times compose by addition along a path. In particular, all
sufficiently large multiples of a state's period have positive return probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]

/-- The set of times `n ∈ ℕ₀` for which the `n`-step transition from `x` to `y` under
`κ` has strictly positive singleton mass. -/
@[expose] def positiveTransitionStepSet (κ : Kernel E E) (x y : E) : Set ℕ :=
  {n : ℕ | 0 < (κ ^ n) x {y}}

/-- The period of `x` is the greatest common divisor of its positive-probability return times,
defined as the natural-number supremum of their common divisors. If no strictly positive time
is a return time with positive probability, the common divisors are unbounded and the natural
supremum is zero. -/
@[expose] def statePeriod (κ : Kernel E E) (x : E) : ℕ :=
  sSup {d : ℕ | ∀ n ∈ positiveTransitionStepSet κ x x, d ∣ n}

/-- A kernel has period `d` when every state has period `d`. -/
@[expose] def HasPeriod (κ : Kernel E E) (d : ℕ) : Prop :=
  ∀ x : E, statePeriod κ x = d

/-- A kernel is aperiodic when every state has period `1`. -/
@[expose] def IsAperiodic (κ : Kernel E E) : Prop :=
  HasPeriod κ 1

-- Proof sketch: this is immediate from the definition of `positiveTransitionStepSet`.
/-- Membership in `positiveTransitionStepSet κ x y` means exactly that the `n`-step transition from `x` to
`y` has strictly positive singleton mass. -/
theorem mem_positiveTransitionStepSet_iff (κ : Kernel E E) (x y : E) (n : ℕ) :
    n ∈ positiveTransitionStepSet κ x y ↔ 0 < (κ ^ n) x {y} := by
  -- Unfolding the set definition turns membership into the claimed inequality.
  rfl

-- Proof sketch: `statePeriod κ x` is defined as the supremum of the common divisors of all
-- positive-probability return times to `x`, so it divides each such return time.
/-- The period of a state divides every time at which the chain can return to that state with
positive probability. -/
theorem statePeriod_dvd_of_mem_positiveTransitionStepSet
    (κ : Kernel E E) (x : E) {n : ℕ} (hn : n ∈ positiveTransitionStepSet κ x x) :
    statePeriod κ x ∣ n := by
  cases n with
  | zero =>
      -- At time `0` the divisibility claim is immediate.
      exact dvd_zero (statePeriod κ x)
  | succ n =>
      let S : Set ℕ := {d : ℕ | ∀ m ∈ positiveTransitionStepSet κ x x, d ∣ m}
      -- The common-divisor set is nonempty because `1` divides every return time.
      have hS_nonempty : S.Nonempty := by
        refine ⟨1, ?_⟩
        intro m hm
        exact one_dvd m
      -- The positive return time `n + 1` bounds every common divisor from above.
      have hS_bddAbove : BddAbove S := by
        refine ⟨Nat.succ n, ?_⟩
        intro d hd
        exact Nat.le_of_dvd (Nat.succ_pos _) (hd (Nat.succ n) hn)
      -- Since `statePeriod κ x` is the supremum of `S`, boundedness puts it back inside `S`.
      have hstate_mem : statePeriod κ x ∈ S := by
        rw [statePeriod]
        exact Nat.sSup_mem hS_nonempty hS_bddAbove
      -- Membership in `S` is exactly the desired divisibility statement at the time `n + 1`.
      exact hstate_mem (Nat.succ n) hn

-- Proof sketch: specialize the defining equalities in `HasPeriod κ d` at the states `x` and `y`.
/-- If a kernel has period `d`, then all states have the same period. -/
theorem statePeriod_eq_of_hasPeriod
    {κ : Kernel E E} {d : ℕ} (hκ : HasPeriod κ d) (x y : E) :
    statePeriod κ x = statePeriod κ y := by
  -- Rewrite both state periods using the global period hypothesis.
  calc
    statePeriod κ x = d := hκ x
    _ = statePeriod κ y := (hκ y).symm

section

variable {F : Type u} [MeasurableSpace F]

-- Proof sketch: unfold `IsAperiodic` and `HasPeriod`; both say exactly that every state period is
-- equal to `1`.
/-- A kernel is aperiodic exactly when it has period `1`. -/
theorem isAperiodic_iff_hasPeriod_one (κ : Kernel F F) :
    IsAperiodic κ ↔ HasPeriod κ 1 :=
  Iff.rfl

end

section

variable [DiscreteMeasurableSpace E]

/-- Time zero belongs to the positive self-return times because the identity transition
returns a state to itself with probability one. -/
theorem zero_mem_positiveTransitionStepSet_self
    (κ : Kernel E E) (x : E) :
    0 ∈ positiveTransitionStepSet κ x x := by
  -- Proof comment: at time `0`, the kernel power is the identity kernel, so the singleton mass at
  -- `x` is exactly `1`.
  rw [mem_positiveTransitionStepSet_iff, pow_zero]
  change 0 < Kernel.id x ({x} : Set E)
  simp [Kernel.id_apply]

/-- Under Chapman–Kolmogorov, a positive transition from `x` to `y` at time `m` and
one from `y` to `z` at time `n` give a positive transition from `x` to `z` at time `m + n`. -/
theorem positiveTransitionStepSet_add_mem
    {κ : Kernel E E} {m n : ℕ} {x y z : E}
    (hxy : m ∈ positiveTransitionStepSet κ x y)
    (hyz : n ∈ positiveTransitionStepSet κ y z) :
    m + n ∈ positiveTransitionStepSet κ x z := by
  -- Proof comment: expand the `(m + n)`-step transition as a kernel integral and keep the
  -- positive contribution coming from the intermediate singleton `{y}`.
  rw [mem_positiveTransitionStepSet_iff] at hxy hyz ⊢
  rw [Kernel.pow_add_apply_eq_lintegral κ m n x (measurableSet_singleton z)]
  have hsingleton_pos :
      0 <
        ∫⁻ b in ({y} : Set E), (κ ^ n) b ({z} : Set E) ∂((κ ^ m) x) := by
    rw [MeasureTheory.lintegral_singleton]
    exact ENNReal.mul_pos hyz.ne' hxy.ne'
  have hmono :
      ∫⁻ b in ({y} : Set E), (κ ^ n) b ({z} : Set E) ∂((κ ^ m) x) ≤
        ∫⁻ b in Set.univ, (κ ^ n) b ({z} : Set E) ∂((κ ^ m) x) :=
    MeasureTheory.lintegral_mono_set (show ({y} : Set E) ⊆ Set.univ from Set.subset_univ _)
  exact lt_of_lt_of_le hsingleton_pos (by simpa [Measure.restrict_univ] using hmono)

/-- The additive closure of the positive-probability self-return times adds no new elements. -/
private theorem mem_positiveTransitionStepSet_self_of_mem_closure
    (κ : Kernel E E) (x : E) {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure (positiveTransitionStepSet κ x x)) :
    n ∈ positiveTransitionStepSet κ x x := by
  -- Proof comment: the self-return times already contain `0` and are closed under addition, so
  -- closure induction reduces directly to the generating set.
  refine AddSubmonoid.closure_induction
      (fun m hm ↦ hm)
      (zero_mem_positiveTransitionStepSet_self κ x)
      (fun a b _ _ ha hb ↦ positiveTransitionStepSet_add_mem ha hb)
      hn

end

/-- The period of a state is the set gcd of its positive-probability self-return times. -/
theorem statePeriod_eq_setGcd [DiscreteMeasurableSpace E]
    (κ : Kernel E E) (x : E) :
    statePeriod κ x = Nat.setGcd (positiveTransitionStepSet κ x x) := by
  let S : Set ℕ := positiveTransitionStepSet κ x x
  let T : Set ℕ := {d : ℕ | ∀ n ∈ S, d ∣ n}
  by_cases hzero : Nat.setGcd S = 0
  · -- Proof comment: if the gcd is `0`, then every return time in `S` is `0`, so every natural
    -- number is a common divisor and the `ℕ`-supremum convention forces the period to be `0`.
    have hS_zero : S ⊆ {0} := Nat.setGcd_eq_zero_iff.mp hzero
    have hT_univ : T = Set.univ := by
      ext d
      constructor
      · intro _
        simp
      · intro _
        simp only [T, Set.mem_ofPred_eq]
        intro n hn
        simp [Set.mem_singleton_iff.mp (hS_zero hn)]
    have hT_not_bddAbove : ¬ BddAbove T := by
      rw [hT_univ]
      exact not_bddAbove_univ
    change sSup T = Nat.setGcd S
    rw [hzero]
    exact Nat.sSup_of_not_bddAbove hT_not_bddAbove
  · -- Proof comment: once the gcd is nonzero, the common-divisor set is bounded above by any
    -- nonzero return time, so the period supremum becomes the maximal common divisor.
    have hT_nonempty : T.Nonempty := by
      refine ⟨1, ?_⟩
      intro n hn
      exact one_dvd n
    have hT_bddAbove : BddAbove T := by
      rcases Nat.exists_ne_zero_of_setGcd_ne_zero hzero with ⟨m, hmS, hm0⟩
      refine ⟨m, ?_⟩
      intro d hd
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hd m hmS)
    have hstate_mem : statePeriod κ x ∈ T := by
      simpa [statePeriod, S, T] using (Nat.sSup_mem hT_nonempty hT_bddAbove : sSup T ∈ T)
    have hsetGcd_mem : Nat.setGcd S ∈ T := by
      intro n hn
      exact Nat.setGcd_dvd_of_mem hn
    have hsetGcd_le : Nat.setGcd S ≤ statePeriod κ x := by
      simpa [statePeriod, S, T] using (le_csSup hT_bddAbove hsetGcd_mem : Nat.setGcd S ≤ sSup T)
    have hstate_le : statePeriod κ x ≤ Nat.setGcd S := by
      have hstate_dvd : statePeriod κ x ∣ Nat.setGcd S :=
        Nat.dvd_setGcd_iff.mpr hstate_mem
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hstate_dvd
    exact le_antisymm hstate_le hsetGcd_le

section

variable [DiscreteMeasurableSpace E]

-- Proof sketch: choose finitely many positive return times whose gcd is `statePeriod κ x`; the
-- Chapman-Kolmogorov semigroup law makes the positive return-time set at `x` closed under
-- addition, and the Frobenius coin-problem argument then shows that every sufficiently large
-- multiple of `statePeriod κ x` is a nonnegative combination of those return times and hence again
-- lies in `positiveTransitionStepSet κ x x`.
/-- For all sufficiently large multipliers `n`, the time `n * statePeriod κ x` is a positive
self-return time of `x`, meaning it belongs to `positiveTransitionStepSet κ x x`.
By `mem_positiveTransitionStepSet_iff`, the corresponding self-return probabilities are strictly
positive. -/
theorem eventually_mul_statePeriod_mem_positiveTransitionStepSet
    (κ : Kernel E E) (x : E) :
    ∃ n_x : ℕ, ∀ ⦃n : ℕ⦄, n_x ≤ n →
      n * statePeriod κ x ∈ positiveTransitionStepSet κ x x := by
  by_cases hperiod_zero : statePeriod κ x = 0
  · -- Proof comment: if the period vanishes, then every multiple is `0`, and the zero-step return
    -- time already belongs to the self-return-time set.
    refine ⟨0, ?_⟩
    intro n hn
    simpa [hperiod_zero] using zero_mem_positiveTransitionStepSet_self κ x
  · let S : Set ℕ := positiveTransitionStepSet κ x x
    -- Proof comment: for positive period, large enough integers divisible by the gcd lie in the
    -- additive closure of `S`, and large multiples of the period satisfy that divisibility.
    obtain ⟨n_x, hn_x⟩ := Nat.exists_mem_closure_of_ge S
    refine ⟨n_x, ?_⟩
    intro n hn
    have hmul_ge : n_x ≤ n * statePeriod κ x := by
      calc
        n_x ≤ n := hn
        _ ≤ n * statePeriod κ x := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hperiod_zero)
    have hclosure :
        n * statePeriod κ x ∈ AddSubmonoid.closure S := by
      -- Proof comment: rewrite the period as the gcd of `S`, then apply the numerical semigroup
      -- eventual-membership theorem at the multiple `n * statePeriod κ x`.
      have hdiv : Nat.setGcd S ∣ n * statePeriod κ x := by
        change Nat.setGcd (positiveTransitionStepSet κ x x) ∣ n * statePeriod κ x
        rw [← statePeriod_eq_setGcd κ x]
        exact dvd_mul_of_dvd_right (dvd_refl (statePeriod κ x)) n
      exact hn_x (n * statePeriod κ x) hmul_ge hdiv
    -- Proof comment: the closure bridge turns eventual closure membership back into actual
    -- membership in the positive self-return-time set.
    simpa [S] using mem_positiveTransitionStepSet_self_of_mem_closure κ x hclosure

end

end ProbabilityTheory
