/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.EqualityConstrained.LagrangeNewton
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accepted step lengths and residual decay

Only the merit test and actual updates in the Lagrange–Newton algorithm
enter these bounds. No regularity or invertibility assumption is required.
-/

public section

noncomputable section

open Filter

namespace LagrangeNewtonMethod

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (m : LagrangeNewtonMethod X Y)

/-- A run can stop. On an infinite run the accepted step lengths have
divergent sum. The index shift omits the unused stage zero. -/
def PersistentSteps : Prop :=
  (∀ j : ℕ, 1 ≤ j → ¬m.terminatedAt j) →
    ¬Summable (fun k : ℕ => m.stepSizeAt (k+1))

/-- Merit after `k` accepted steps, starting at stage one. -/
def meritAfter (k : ℕ) : ℝ := m.meritFunction (m.iterate (k+1)) (m.multiplier (k+1))

theorem stepSizeAt_pos (k : ℕ) : 0 < m.stepSizeAt k := by
  unfold stepSizeAt lagrangeNewtonStepSize
  positivity

/-- Frequent steps of any fixed positive length suffice. -/
theorem persistentSteps_of_frequently
    (h : (∀ j : ℕ, 1 ≤ j → ¬m.terminatedAt j) →
      ∃ δ > (0:ℝ), ∃ᶠ k in atTop, δ ≤ m.stepSizeAt k) :
    m.PersistentSteps := by
  intro live hsum
  obtain ⟨δ, hp, hf⟩ := h live
  have hs : Summable m.stepSizeAt := (summable_nat_add_iff 1).mp hsum
  exact hf (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hp) |>.mono
    (fun k hk => not_le.mpr hk))

theorem persistentSteps_of_full
    (h : (∀ j : ℕ, 1 ≤ j → ¬m.terminatedAt j) →
      ∀ᶠ k in atTop, m.stepSizeAt k = 1) :
    m.PersistentSteps := by
  apply m.persistentSteps_of_frequently
  intro live
  exact ⟨1, zero_lt_one, ((h live).mono (fun _ he => he.ge)).frequently⟩

/-- Before termination, accumulated step length bounds the residual
exponentially. Only the finitely many tested steps are needed. -/
theorem meritAfter_le_exp (n : ℕ)
    (h : ∀ k : ℕ, k < n → ¬m.terminatedAt (k+1)) :
    m.meritAfter n ≤
      Real.exp (-m.beta * ∑ i ∈ Finset.range n, m.stepSizeAt (i+1)) * m.meritAfter 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self _)
    have hpos : 0 ≤ m.meritAfter n := m.tolerance_nonneg.trans (lt_of_not_ge hn).le
    have hd : m.meritAfter (n+1) ≤ (1 - m.beta * m.stepSizeAt (n+1)) * m.meritAfter n := by
      unfold meritAfter
      rw [m.iterate_succ_eq_trialPoint (Nat.succ_pos n) hn,
        m.multiplier_succ_eq_trialMultiplier (Nat.succ_pos n) hn]
      exact m.sufficientDecrease_at (Nat.succ_pos n) hn
    have he : 1 - m.beta * m.stepSizeAt (n+1) ≤ Real.exp (-m.beta * m.stepSizeAt (n+1)) := by
      linarith only [Real.add_one_le_exp (-m.beta * m.stepSizeAt (n+1))]
    rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm (Real.exp _), mul_assoc]
    exact hd.trans ((mul_le_mul_of_nonneg_right he hpos).trans
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (Real.exp_pos _).le))

theorem merit_tendsto_zero (hs : m.PersistentSteps)
    (live : ∀ j : ℕ, 1 ≤ j → ¬m.terminatedAt j) :
    Tendsto (fun k => m.meritFunction (m.iterate k) (m.multiplier k)) atTop (nhds 0) := by
  have hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, m.stepSizeAt (i+1)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun k => (m.stepSizeAt_pos (k+1)).le)).mp (hs live)
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_iff_neg hsum).mpr (neg_neg_of_pos m.beta_mem.1))
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero (fun k => m.tolerance_nonneg.trans (lt_of_not_ge
    (live (k+1) (Nat.succ_pos k))).le) (fun k => m.meritAfter_le_exp k
      (fun i _ => live (i+1) (Nat.succ_pos i)))
  simpa only [Function.comp_def, zero_mul] using he.mul_const (m.meritAfter 0)

end LagrangeNewtonMethod
