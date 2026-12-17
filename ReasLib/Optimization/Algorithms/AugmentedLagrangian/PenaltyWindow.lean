/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Simultaneous small residuals under coordinatewise penalty updates

The weight of a coordinate may stay constant for an arbitrarily long time.
A quadratic lower bound for every weight at every large index would therefore
be unjustified. Instead, in a sufficiently late window any large residual
forces its own weight to cross the same threshold. Each coordinate can make
that crossing at most once.
-/

public section

open Filter

namespace AugmentedLagrangianMethod

/-- A linear bound on the weighted squared residuals and the rule
"contract by a factor of four or raise the penalty to at least the squared
stage number" give simultaneous small residuals in each sufficiently late
window of length one more than the number of constraints. -/
theorem eventually_exists_small_penalty_residuals
    {m : ℕ} (w v : ℕ → Fin m → ℝ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hp : ∀ i, 0 < w 1 i)
    (hv : ∀ k i, 0 ≤ v k i)
    (hm : ∀ j k, 1 ≤ j → j ≤ k → ∀ i, w j i ≤ w k i)
    (hstep : ∀ k, 1 ≤ k → ∀ i, v (k + 1) i ≤ 1 / 4 * v k i ∨ (k : ℝ) ^ 2 ≤ w (k + 1) i)
    (hb : ∀ k, 1 ≤ k → ∀ i, w k i * v (k + 1) i ^ 2 ≤ C * k) :
    ∀ᶠ N : ℕ in atTop, ∃ k, 2 * N ≤ k ∧ k ≤ 2 * N + m ∧ ∀ i, v (k + 1) i ≤ ε := by
  have he (a : ℝ) (ha : 0 < a) :
      ∀ᶠ N : ℕ in atTop, 3 * C * N < a * ((N : ℝ) * ε) ^ 2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (3 * C / (a * ε ^ 2))), eventually_ge_atTop 1] with N h hN
    have h' := (div_lt_iff₀ (by positivity : 0 < a * ε ^ 2)).mp h
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    nlinarith only [mul_lt_mul_of_pos_right h' hn]
  filter_upwards [eventually_ge_atTop (m + 1), he 1 one_pos,
    eventually_all.mpr (fun i => he (w 1 i) (hp i))] with N hNm hN hi
  have hN1 : 1 ≤ N := by omega
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have cross (k : ℕ) (hk : 2 * N ≤ k) (hk' : k ≤ 2 * N + m) (i : Fin m)
      (hbig : ε < v (k + 1) i) :
      w k i < (N : ℝ) ^ 2 ∧ (N : ℝ) ^ 2 ≤ w (k + 1) i := by
    have hlow : w k i < (N : ℝ) ^ 2 := by
      by_contra! h
      have hu : (k : ℝ) ≤ 3 * N := by exact_mod_cast (show k ≤ 3 * N by omega)
      have hh : (N : ℝ) ^ 2 * ε ^ 2 ≤ w k i * v (k + 1) i ^ 2 :=
        mul_le_mul h (by gcongr) (sq_nonneg _) ((sq_nonneg _).trans h)
      nlinarith only [hh.trans (hb k (by omega) i), mul_le_mul_of_nonneg_left hu hC, hN]
    refine ⟨hlow, ?_⟩
    by_contra! h
    have shrink (j : ℕ) (hj : N ≤ j) (hjk : j ≤ k) : v (j + 1) i ≤ 1 / 4 * v j i := by
      refine (hstep j (by omega) i).resolve_right ?_
      intro hf
      have hpow : (N : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by gcongr
      exact h.not_ge (hpow.trans (hf.trans (hm _ _ (by omega) (Nat.succ_le_succ hjk) i)))
    have hdec (j : ℕ) (hj : N + 1 ≤ j) (hjk : j ≤ k + 1) :
        ((j : ℝ) - N) * v j i ≤ v (N + 1) i := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hj' : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
        have ht := shrink j (by omega) (by omega)
        rw [Nat.cast_succ]
        apply le_trans _ (ih (by omega))
        nlinarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ (j : ℝ) + 1 - N),
          mul_le_mul_of_nonneg_right hj' (hv j i), hv j i]
    have hs : (N : ℝ) * ε ≤ v (N + 1) i := by
      apply le_trans _ (hdec _ (by omega) le_rfl)
      have hkr : 2 * (N : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_succ]
      exact mul_le_mul (by linarith) hbig.le hε.le (by linarith)
    have hsq : w 1 i * ((N : ℝ) * ε) ^ 2 ≤ w N i * v (N + 1) i ^ 2 :=
      mul_le_mul (hm 1 N le_rfl hN1 i) (by gcongr) (sq_nonneg _) ((hp i).le.trans
        (hm 1 N le_rfl hN1 i))
    nlinarith only [hi i, hsq.trans (hb N hN1 i), mul_nonneg hC hNp.le]
  by_contra! hbad
  have hlarge (j : Fin (m + 1)) : ∃ i, ε < v (2 * N + j.val + 1) i :=
    hbad _ (by omega) (by omega)
  choose f hf using hlarge
  have hinj : Function.Injective f := by
    have hne (a b : Fin (m + 1)) (hab : a < b) : f a ≠ f b := by
      intro heq
      have hlo := (cross _ (by omega) (by omega) _ (hf a)).2
      have hhi := (cross _ (by omega) (by omega) _ (hf b)).1
      rw [heq] at hlo
      exact hhi.not_ge (hlo.trans (hm _ _ (by omega) (by omega) _))
    intro a b heq
    exact le_antisymm (le_of_not_gt (fun h => hne b a h heq.symm))
      (le_of_not_gt (fun h => hne a b h heq))
  simpa using Fintype.card_le_of_injective f hinj

end AugmentedLagrangianMethod
