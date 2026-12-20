/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Lp.CausalResolvent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal feedback on two-block sequences

The zero-state feedback operator combines a one-step delay and the causal
resolvent of the difference between two input blocks. The module identifies
the output blocks and the stored multiplier sequence. For a discount
`0 ≤ α < 1`, it bounds the feedback gain on each finite prefix and on all
of ℓ², proving square summability of the output and the zero-state sequence.
-/

@[expose] public section

open scoped ENNReal

namespace ADMM.UnitCircle.Causal

variable {E : Type*} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

/-- Zero-state feedback on a two-block sequence. The causal resolvent of the input
difference enters the first block with weight `-γ` and the second with weight `γ`.
The remaining terms are the delayed second block scaled by `α` and the current first
block, respectively. -/
def feedbackOperator (α γ : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) : Fin 2 → E :=
  let K := causalResolvent α (fun j ↦ y j 0 - y j 1)
  fun b ↦ if b = 0 then α • delay (fun j ↦ y j 1) k + (-γ) • K k
    else y k 0 + γ • K k

/-- The first output block is the delayed second input block scaled by `α`, plus
the causal resolvent of the input difference scaled by `-γ`. -/
@[simp] theorem feedbackOperator_first (α γ : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    feedbackOperator α γ y k 0 =
      α • delay (fun j ↦ y j 1) k + (-γ) • causalResolvent α (fun j ↦ y j 0 - y j 1) k := by
  simp [feedbackOperator]

/-- The second output block is the current first input block plus the causal
resolvent of the input difference scaled by `γ`. -/
@[simp] theorem feedbackOperator_second (α γ : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    feedbackOperator α γ y k 1 =
      y k 0 + γ • causalResolvent α (fun j ↦ y j 0 - y j 1) k := by
  simp [feedbackOperator]

/-- Two-block feedback commutes with real scalar multiplication of the entire input sequence. -/
theorem feedbackOperator_smul (α γ a : ℝ) (y : ℕ → Fin 2 → E) :
    feedbackOperator α γ (a • y) = a • feedbackOperator α γ y := by
  have hdiff : (fun j ↦ (a • y) j 0 - (a • y) j 1) =
      a • (fun j ↦ y j 0 - y j 1) := by funext j; simp [smul_sub]
  have hdelay : delay (fun j ↦ (a • y) j 1) = a • delay (fun j ↦ y j 1) := by
    funext k
    cases k <;> simp
  have hK (k : ℕ) : causalResolvent α (fun j ↦ (a • y) j 0 - (a • y) j 1) k =
      a • causalResolvent α (fun j ↦ y j 0 - y j 1) k := by
    rw [hdiff, causalResolvent_smul]
    rfl
  funext k b
  fin_cases b
  · change feedbackOperator α γ (a • y) k 0 = a • feedbackOperator α γ y k 0
    rw [feedbackOperator_first, feedbackOperator_first, hK, hdelay]
    simp only [Pi.smul_apply]
    module
  · change feedbackOperator α γ (a • y) k 1 = a • feedbackOperator α γ y k 1
    rw [feedbackOperator_second, feedbackOperator_second, hK]
    simp only [Pi.smul_apply]
    module

/-- For a discount `0 ≤ α < 1`, two-block feedback has finite-prefix ℓ₂ gain at
most `1 + α + 4 * |γ| * (α / (1 - α))` on arbitrary input sequences. -/
theorem feedbackOperator_prefix_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (γ : ℝ) (y : ℕ → Fin 2 → E) (T : ℕ) :
    ‖truncate T (feedbackOperator α γ y)‖ ≤
      (1 + α + 4 * |γ| * (α / (1 - α))) * ‖truncate T y‖ := by
  let q := fun k ↦ y k 0
  let η := fun k ↦ y k 1
  let K := causalResolvent α (q - η)
  let A := α / (1 - α)
  have hA : 0 ≤ A := div_nonneg hα0 (sub_pos.mpr hα1).le
  have hq : ‖truncate T q‖ ≤ ‖truncate T y‖ :=
    truncate_norm_le_of_pointwise _ _ (fun k ↦ norm_le_pi_norm (y k) 0) T
  have hη : ‖truncate T η‖ ≤ ‖truncate T y‖ :=
    truncate_norm_le_of_pointwise _ _ (fun k ↦ norm_le_pi_norm (y k) 1) T
  have hdiff : ‖truncate T (q - η)‖ ≤ 2 * ‖truncate T y‖ := by
    have heq : truncate T (q - η) = truncate T q - truncate T η := by
      ext k
      by_cases hk : k < T <;> simp [hk]
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hK : ‖truncate T K‖ ≤ 2 * A * ‖truncate T y‖ := by
    exact (causalResolvent_prefix_norm_le hα0 hα1 (q - η) T).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hdiff hA])
  have hF : ‖truncate T (fun k ↦ feedbackOperator α γ y k 0)‖ ≤
      α * ‖truncate T y‖ + |γ| * (2 * A * ‖truncate T y‖) := by
    have heq : (fun k ↦ feedbackOperator α γ y k 0) = α • delay η + (-γ) • K := rfl
    rw [heq, truncate_add, truncate_smul, truncate_smul]
    have h := norm_add_le (α • truncate T (delay η)) ((-γ) • truncate T K)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hα0, abs_neg] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((delay_prefix_norm_le η T).trans hη) hα0)
      (mul_le_mul_of_nonneg_left hK (abs_nonneg γ)))
  have hJ : ‖truncate T (fun k ↦ feedbackOperator α γ y k 1)‖ ≤
      ‖truncate T y‖ + |γ| * (2 * A * ‖truncate T y‖) := by
    have heq : (fun k ↦ feedbackOperator α γ y k 1) = q + γ • K := rfl
    rw [heq, truncate_add, truncate_smul]
    have h := norm_add_le (truncate T q) (γ • truncate T K)
    rw [norm_smul, Real.norm_eq_abs] at h
    exact h.trans (add_le_add hq (mul_le_mul_of_nonneg_left hK (abs_nonneg γ)))
  have h := (truncate_pair_norm_le (feedbackOperator α γ y) T).trans
    (add_le_add hF hJ)
  convert! h using 1 <;> dsimp [A] <;> ring

/-- The zero-state multiplier memory from the two output blocks. -/
def zeroStateMemory (α : ℝ) (y : ℕ → Fin 2 → E) : ℕ → E :=
  (fun k ↦ y k 0 - y k 1) + causalResolvent α (fun k ↦ y k 0 - y k 1)

/-- Scaling the one-step delay of the zero-state memory by `α` recovers the
strictly causal resolvent of the two-block difference. -/
theorem zeroStateMemory_delay (α : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    α • delay (zeroStateMemory α y) k =
      causalResolvent α (fun j ↦ y j 0 - y j 1) k := by
  cases k with
  | zero => simp
  | succ k => rfl

/-- The memory minus its scaled delay recovers the current difference between
the first and second input blocks. -/
theorem zeroStateMemory_difference (α : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    zeroStateMemory α y k - α • delay (zeroStateMemory α y) k = y k 0 - y k 1 := by
  rw [zeroStateMemory_delay]
  change (y k 0 - y k 1) + _ - _ = _
  module

/-- The memory plus its delay scaled by `(γ - 1) * α` equals the second
coordinate of the feedback residual. -/
theorem zeroStateMemory_multiplier (α γ : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    zeroStateMemory α y k + ((γ - 1) * α) • delay (zeroStateMemory α y) k =
      feedbackOperator α γ y k 1 - y k 1 := by
  rw [mul_smul, zeroStateMemory_delay, feedbackOperator_second]
  change (y k 0 - y k 1) + _ + _ = _
  module

/-- The negative discounted difference of the second input block, minus the
multiplier combination, equals the first coordinate of the feedback residual. -/
theorem zeroStateMemory_normal_first (α γ : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) :
    -(y k 1 - α • delay (fun j ↦ y j 1) k) -
      (zeroStateMemory α y k + ((γ - 1) * α) • delay (zeroStateMemory α y) k) =
      feedbackOperator α γ y k 0 - y k 0 := by
  rw [zeroStateMemory_multiplier, feedbackOperator_second, feedbackOperator_first]
  module

/-- For `0 ≤ α < 1`, the zero-state multiplier memory of a square-summable
two-block sequence is square summable. -/
theorem zeroStateMemory_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y : ℕ → Fin 2 → E) (hy : Memℓp y 2) : Memℓp (zeroStateMemory α y) 2 := by
  have hq : Memℓp (fun k ↦ y k 0) 2 := hy.mono' (fun k ↦ norm_le_pi_norm (y k) 0)
  have hη : Memℓp (fun k ↦ y k 1) 2 := hy.mono' (fun k ↦ norm_le_pi_norm (y k) 1)
  have hd : Memℓp (fun k ↦ y k 0 - y k 1) 2 := hq.sub hη
  exact hd.add (causalResolvent_memℓp hα0 hα1 _ hd)

/-- State order is `(eta,w)`, matching the supply symbol's two columns. -/
def zeroState (α : ℝ) (y : ℕ → Fin 2 → E) (k : ℕ) : Fin 2 → E :=
  fun i ↦ if i = 0 then y k 1 else zeroStateMemory α y k

/-- For `0 ≤ α < 1`, the ordered zero-state sequence of a square-summable
two-block input is square summable. -/
theorem zeroState_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y : ℕ → Fin 2 → E) (hy : Memℓp y 2) : Memℓp (zeroState α y) 2 := by
  apply memℓp_pair
  · simpa [zeroState] using
      hy.mono' (fun k ↦ norm_le_pi_norm (y k) 1)
  · simpa [zeroState] using
      zeroStateMemory_memℓp hα0 hα1 y hy

/-- For `0 ≤ α < 1`, the linear feedback preserves square summability.
The uniform finite-prefix bound uses gain `1 + α + 4 * |γ| * (α / (1 - α))`. -/
theorem feedbackOperator_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (γ : ℝ) (y : ℕ → Fin 2 → E) (hy : Memℓp y 2) :
    Memℓp (feedbackOperator α γ y) 2 := by
  let L := 1 + α + 4 * |γ| * (α / (1 - α))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  apply memℓp_of_truncate_norm_le
    (B := L * ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ Fin 2 → E) 2)‖)
  intro T
  exact (feedbackOperator_prefix_norm_le hα0 hα1 γ y T).trans
    (mul_le_mul_of_nonneg_left
      (truncate_norm_le T (⟨y, hy⟩ : lp (fun _ : ℕ ↦ Fin 2 → E) 2)) hL)

/-- For `0 ≤ α < 1`, the full ℓ₂ norm of the feedback output is bounded by
`1 + α + 4 * |γ| * (α / (1 - α))` times the input norm. -/
theorem feedbackOperator_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (γ : ℝ) (y : ℕ → Fin 2 → E) (hy : Memℓp y 2) :
    ‖(⟨feedbackOperator α γ y, feedbackOperator_memℓp hα0 hα1 γ y hy⟩ :
      lp (fun _ : ℕ ↦ Fin 2 → E) 2)‖ ≤
      (1 + α + 4 * |γ| * (α / (1 - α))) *
        ‖(⟨y, hy⟩ : lp (fun _ : ℕ ↦ Fin 2 → E) 2)‖ := by
  apply norm_le_of_truncate_norm_le
  intro T
  have hL : 0 ≤ 1 + α + 4 * |γ| * (α / (1 - α)) := by positivity
  exact (feedbackOperator_prefix_norm_le hα0 hα1 γ y T).trans
    (mul_le_mul_of_nonneg_left
      (truncate_norm_le T (⟨y, hy⟩ : lp (fun _ : ℕ ↦ Fin 2 → E) 2)) hL)

end ADMM.UnitCircle.Causal
