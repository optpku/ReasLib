/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Normed.Lp.TwoBlockFeedback
public import ReasLib.Optimization.Algorithms.ADMM.InitialForcing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Discounted ADMM recursion with arbitrary initial state

The discounted proximal inputs decompose into the response of the zero-state
feedback operator to the discounted outputs and an explicit forcing from the
initial position and multiplier. The causal resolvent sums the multiplier
increments. Adding back the discounted initial multiplier recovers the actual
multiplier sequence, which is square summable whenever the discounted outputs
are square summable and the discount lies in `[0, 1)`.
-/

@[expose] public section

open scoped ENNReal

namespace ADMM.UnitCircle.Causal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discounted outputs; index zero represents the first updated iterate. -/
noncomputable def discountedOutputs (α : ℝ) (q η : ℕ → E) (k : ℕ) : Fin 2 → E :=
  fun b ↦ if b = 0 then α ^ (k + 1) • q (k + 1) else α ^ (k + 1) • η (k + 1)

/-- The actual proximal inputs in the centered scaled reduced iteration. -/
noncomputable def initializedInputs (α γ : ℝ) (q η w : ℕ → E) (k : ℕ) : Fin 2 → E :=
  fun b ↦ if b = 0 then α ^ (k + 1) • (η k - γ • w k)
    else α ^ (k + 1) • (q (k + 1) + γ • w k)

/-- The zero-state resolvent differs from the discounted actual state by
exactly the geometrically discounted initial state. -/
theorem initialized_resolvent_identity (α : ℝ) (q η w : ℕ → E)
    (hrec : ∀ k, w (k + 1) = w k + q (k + 1) - η (k + 1)) (k : ℕ) :
    causalResolvent α (fun j ↦ discountedOutputs α q η j 0 -
      discountedOutputs α q η j 1) k = α ^ (k + 1) • (w k - w 0) := by
  have hdiff :
      (fun j ↦ discountedOutputs α q η j 0 - discountedOutputs α q η j 1) =
        (fun j ↦ α ^ (j + 1) • (w (j + 1) - w j)) := by
    funext j
    simp only [discountedOutputs, Fin.isValue, ite_true, one_ne_zero, ite_false]
    rw [← smul_sub, hrec j]
    module
  rw [hdiff]
  exact causalResolvent_discounted_difference α w k

/-- Under the multiplier update law, the discounted proximal inputs equal the
initial forcing from the starting position and multiplier plus the causal
zero-state feedback of the discounted outputs. -/
theorem initializedInputs_feedback (α γ : ℝ) (q η w : ℕ → E)
    (hrec : ∀ k, w (k + 1) = w k + q (k + 1) - η (k + 1)) :
    initializedInputs α γ q η w = initialForcing α γ (η 0) (w 0) +
      feedbackOperator α γ (discountedOutputs α q η) := by
  funext k b
  fin_cases b
  · change α ^ (k + 1) • (η k - γ • w k) = initialForcing α γ (η 0) (w 0) k 0 +
      feedbackOperator α γ (discountedOutputs α q η) k 0
    rw [initialForcing_first, feedbackOperator_first, initialized_resolvent_identity α q η w hrec]
    have hd := initialized_delayed_position α η k
    change (if k = 0 then α • η 0 else 0) +
      α • delay (fun j ↦ discountedOutputs α q η j 1) k = α ^ (k + 1) • η k at hd
    rw [show α ^ (k + 1) • (η k - γ • w k) =
      α ^ (k + 1) • η k + (-γ) • (α ^ (k + 1) • w k) by module]
    rw [← hd]
    module
  · change α ^ (k + 1) • (q (k + 1) + γ • w k) = initialForcing α γ (η 0) (w 0) k 1 +
      feedbackOperator α γ (discountedOutputs α q η) k 1
    rw [initialForcing_second, feedbackOperator_second,
      initialized_resolvent_identity α q η w hrec]
    simp only [discountedOutputs, Fin.isValue, ite_true]
    module

/-- Reconstruct discounted multiplier memory by adding the difference of the two output
blocks, its zero-initialized causal resolvent, and the discounted initial multiplier state. -/
def reconstructedMemory (α : ℝ) (y : ℕ → Fin 2 → E) (w₀ : E) : ℕ → E :=
  (fun k ↦ y k 0 - y k 1) + causalResolvent α (fun k ↦ y k 0 - y k 1) +
    ReasLib.geometricTail α w₀

/-- For `0 ≤ α < 1`, reconstruction from square-summable two-block outputs and
any initial multiplier gives a square-summable memory sequence. -/
theorem reconstructedMemory_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y : ℕ → Fin 2 → E) (hy : Memℓp y 2) (w₀ : E) :
    Memℓp (reconstructedMemory α y w₀) 2 := by
  have hq : Memℓp (fun k ↦ y k 0) 2 :=
    hy.mono' (fun k ↦ norm_le_pi_norm (y k) 0)
  have hη : Memℓp (fun k ↦ y k 1) 2 :=
    hy.mono' (fun k ↦ norm_le_pi_norm (y k) 1)
  have hd : Memℓp (fun k ↦ y k 0 - y k 1) 2 := hq.sub hη
  exact (hd.add (causalResolvent_memℓp hα0 hα1 _ hd)).add
    (ReasLib.geometricTail_memℓp hα0 hα1 w₀)

/-- The reconstructed memory is precisely the actual discounted multiplier
state at every time; no bound on the state is used in this identity. -/
theorem reconstructedMemory_identity (α : ℝ) (q η w : ℕ → E)
    (hrec : ∀ k, w (k + 1) = w k + q (k + 1) - η (k + 1)) (k : ℕ) :
    discountedOutputs α q η k 0 - discountedOutputs α q η k 1 +
      causalResolvent α (fun j ↦ discountedOutputs α q η j 0 -
        discountedOutputs α q η j 1) k + ReasLib.geometricTail α (w 0) k =
      α ^ (k + 1) • w (k + 1) := by
  rw [initialized_resolvent_identity α q η w hrec, hrec]
  simp only [discountedOutputs, ReasLib.geometricTail, Fin.isValue, ite_true, one_ne_zero, ite_false]
  module

end ADMM.UnitCircle.Causal
