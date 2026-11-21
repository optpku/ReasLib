module

public import ReasLib.Analysis.Normed.Lp.CausalResolvent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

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

end ADMM.UnitCircle.Causal
