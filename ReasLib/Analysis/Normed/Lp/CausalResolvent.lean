/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Normed.Lp.Truncation
public import Mathlib.Data.Stream.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The causal resolvent of the one-sided delay

The one-sided delay inserts a zero at the start of a sequence and
does not increase its finite-prefix ℓ₂ norm. The causal resolvent
starts at zero and obeys the recurrence `r (k + 1) = α • (v k + r k)`.
For `0 ≤ α < 1` its prefix norms are bounded by `α / (1 - α)` times
the corresponding input norms, so it preserves square summability.
On discounted successive differences the recurrence telescopes to
the discounted displacement from the initial state.
-/

@[expose] public section

open scoped ENNReal

namespace ADMM.UnitCircle.Causal

variable {E : Type*} [NormedAddCommGroup E]

/-- One-sided delay, with an explicit zero before the first time index. -/
def delay (v : ℕ → E) : ℕ → E :=
  Stream'.cons 0 v

/-- The one-sided delay has zero as its initial coordinate. -/
@[simp] theorem delay_zero (v : ℕ → E) : delay v 0 = 0 := rfl
/-- The delayed sequence at a successor index equals the input at the preceding index. -/
@[simp] theorem delay_succ (v : ℕ → E) (k : ℕ) : delay v (k + 1) = v k := rfl

/-- The one-sided delay does not increase the ℓ₂ norm at any finite cutoff. -/
theorem delay_prefix_norm_le (v : ℕ → E) (T : ℕ) :
    ‖truncate T (delay v)‖ ≤ ‖truncate T v‖ := by
  cases T with
  | zero =>
      have ht (w : ℕ → E) : truncate 0 w = 0 := by ext k; simp
      rw [ht, ht]
  | succ T =>
    have hsq : ‖truncate (T + 1) (delay v)‖ ^ 2 = ‖truncate T v‖ ^ 2 := by
      rw [truncate_norm_sq, truncate_norm_sq, Finset.sum_range_succ']
      simp
    have hnorm : ‖truncate (T + 1) (delay v)‖ = ‖truncate T v‖ := by
      nlinarith [norm_nonneg (truncate (T + 1) (delay v)), norm_nonneg (truncate T v)]
    rw [hnorm]
    exact truncate_norm_mono (Nat.le_succ T) v

section Scalar

variable [NormedSpace ℝ E]

/-- The strictly causal resolvent `α S (I-α S)⁻¹`, defined on arbitrary
sequences before square summability is known. -/
def causalResolvent (α : ℝ) (v : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => α • (v k + causalResolvent α v k)

/-- The scalar causal resolvent starts at zero. -/
@[simp] theorem causalResolvent_zero (α : ℝ) (v : ℕ → E) :
    causalResolvent α v 0 = 0 := rfl

/-- At each successor, the resolvent scales the sum of the preceding input and state. -/
@[simp] theorem causalResolvent_succ (α : ℝ) (v : ℕ → E) (k : ℕ) :
    causalResolvent α v (k + 1) = α • (v k + causalResolvent α v k) := rfl

/-- The strictly causal resolvent of discounted successive differences is the
discounted displacement from the initial state. -/
theorem causalResolvent_discounted_difference (α : ℝ) (w : ℕ → E) (k : ℕ) :
    causalResolvent α (fun j ↦ α ^ (j + 1) • (w (j + 1) - w j)) k =
      α ^ (k + 1) • (w k - w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [causalResolvent_succ, ih, ← smul_add, smul_smul, pow_succ α (k + 1), mul_comm α]
      module

/-- The one-step initial position is the only impulse created by the delay. -/
theorem initialized_delayed_position (α : ℝ) (η : ℕ → E) (k : ℕ) :
    (if k = 0 then α • η 0 else 0) +
      α • delay (fun j ↦ α ^ (j + 1) • η (j + 1)) k = α ^ (k + 1) • η k := by
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, delay_succ, zero_add, pow_succ, smul_smul]
      module

/-- The scalar causal resolvent is the scaled delay of the input plus the resolvent. -/
theorem causalResolvent_eq_delay (α : ℝ) (v : ℕ → E) :
    causalResolvent α v = α • delay (v + causalResolvent α v) := by
  funext k
  cases k <;> simp

/-- The geometric resolvent bound holds on every finite prefix. Its proof
uses an absorbable delay estimate, so it needs no prior `ℓ₂` membership. -/
theorem causalResolvent_prefix_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v : ℕ → E) (T : ℕ) :
    ‖truncate T (causalResolvent α v)‖ ≤ α / (1 - α) * ‖truncate T v‖ := by
  have h : ‖truncate T (causalResolvent α v)‖ ≤
      α * (‖truncate T v‖ + ‖truncate T (causalResolvent α v)‖) := by
    calc
      ‖truncate T (causalResolvent α v)‖ =
          α * ‖truncate T (delay (v + causalResolvent α v))‖ := by
        conv_lhs => rw [causalResolvent_eq_delay]
        rw [truncate_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
      _ ≤ α * ‖truncate T (v + causalResolvent α v)‖ :=
        mul_le_mul_of_nonneg_left (delay_prefix_norm_le _ _) hα0
      _ ≤ _ := by
        rw [truncate_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hα0
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hα1)).mpr
  nlinarith

/-- For `0 ≤ α < 1`, the zero-initialized causal resolvent preserves square
summability in any real normed space, by its uniform finite-prefix bound. -/
theorem causalResolvent_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v : ℕ → E) (hv : Memℓp v 2) : Memℓp (causalResolvent α v) 2 := by
  apply memℓp_of_truncate_norm_le
    (B := α / (1 - α) * ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ E) 2)‖)
  intro T
  exact (causalResolvent_prefix_norm_le hα0 hα1 v T).trans
    (mul_le_mul_of_nonneg_left
      (truncate_norm_le T (⟨v, hv⟩ : lp (fun _ : ℕ ↦ E) 2))
      (div_nonneg hα0 (sub_pos.mpr hα1).le))

/-- The scalar causal resolvent commutes with real scalar multiplication of the input. -/
@[simp] theorem causalResolvent_smul (α a : ℝ) (v : ℕ → E) :
    causalResolvent α (a • v) = a • causalResolvent α v := by
  funext k
  induction k with
  | zero => simp
  | succ k ih => simp only [causalResolvent_succ, Pi.smul_apply, ih]; module

/-- The resolvent at index `k` depends only on input coordinates strictly below `k`. -/
theorem causalResolvent_prefix_congr (α : ℝ) {v w : ℕ → E} (k : ℕ)
    (h : ∀ j < k, v j = w j) : causalResolvent α v k = causalResolvent α w k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [causalResolvent_succ, causalResolvent_succ, h k (Nat.lt_succ_self k),
        ih (fun j hj ↦ h j (Nat.lt_trans hj (Nat.lt_succ_self k)))]

end Scalar

end ADMM.UnitCircle.Causal
