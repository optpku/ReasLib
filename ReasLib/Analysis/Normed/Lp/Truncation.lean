/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite prefixes of square-summable sequences

Truncation retains a sequence below a given cutoff and sets all later terms to
zero. Its squared ℓ² norm is the finite sum of squared norms before the cutoff,
and the prefixes converge pointwise to the original sequence. A uniform bound on
their ℓ² norms gives square summability and the same bound for the full sequence.
The prefix estimates also give square summability of a two-block sequence from
square summability in each block.
-/

@[expose] public section

open Filter
open scoped BigOperators ENNReal

namespace ADMM.UnitCircle.Causal

variable {E : Type*} [NormedAddCommGroup E]

/-- Every finite prefix of an arbitrary sequence is canonically an `ℓ₂` vector. -/
noncomputable def truncate (T : ℕ) (v : ℕ → E) : lp (fun _ : ℕ ↦ E) 2 :=
  ⟨fun k ↦ if k < T then v k else 0, by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply (Set.finite_Iio T).subset
    intro k hk
    by_contra h
    change ¬ k < T at h
    simp only [Set.mem_ofPred_eq, ite_eq_right h, ne_eq, not_true_eq_false] at hk⟩

/-- A truncated sequence agrees with the input below the cutoff and is zero elsewhere. -/
@[simp] theorem truncate_apply (T : ℕ) (v : ℕ → E) (k : ℕ) :
    truncate T v k = if k < T then v k else 0 := rfl

/-- Sequences that agree below a cutoff have equal truncations at that cutoff. -/
theorem truncate_congr {T : ℕ} {v w : ℕ → E} (h : ∀ k < T, v k = w k) :
    truncate T v = truncate T w := by
  ext k
  by_cases hk : k < T
  · simp [hk, h k hk]
  · simp [hk]

/-- Truncation distributes over pointwise addition of sequences. -/
@[simp] theorem truncate_add (T : ℕ) (v w : ℕ → E) :
    truncate T (v + w) = truncate T v + truncate T w := by
  ext k
  by_cases hk : k < T <;> simp [hk]

/-- Truncating the zero sequence gives the zero ℓ₂ vector. -/
@[simp] theorem truncate_zero (T : ℕ) :
    truncate T (0 : ℕ → E) = 0 := by
  ext k
  simp

/-- Truncation at a fixed cutoff is idempotent. -/
@[simp] theorem truncate_truncate (T : ℕ) (v : ℕ → E) :
    truncate T (truncate T v) = truncate T v := by
  ext k
  by_cases hk : k < T <;> simp [hk]

/-- Restriction to a prefix decreases the `ℓ₂` norm, whenever the full
sequence has already been shown square summable. -/
theorem truncate_norm_le (T : ℕ) (v : lp (fun _ : ℕ ↦ E) 2) :
    ‖truncate T v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (ne_of_gt zero_lt_two : (2 : ℝ≥0∞) ≠ 0)
  intro k
  by_cases hk : k < T <;> simp [hk, norm_nonneg]

/-- Finite prefixes converge pointwise without any summability hypothesis. -/
theorem truncate_tendsto (v : ℕ → E) :
    Tendsto (fun T : ℕ ↦ (truncate T v : ℕ → E)) atTop (nhds v) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with T hT
  simp [hT]

/-- A uniform bound on the ℓ₂ norms of all finite prefixes implies square summability
of the original sequence. -/
theorem memℓp_of_truncate_norm_le {v : ℕ → E} {B : ℝ}
    (hB : ∀ T : ℕ, ‖truncate T v‖ ≤ B) : Memℓp v 2 := by
  apply lp.memℓp_of_tendsto (F := fun T ↦ truncate T v) ?_ (truncate_tendsto v)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨B, ?_⟩
  rintro _ ⟨T, rfl⟩
  exact hB T

/-- The full norm inherits the same uniform finite-prefix bound. -/
theorem norm_le_of_truncate_norm_le {v : ℕ → E} {B : ℝ}
    (hB : ∀ T : ℕ, ‖truncate T v‖ ≤ B) :
    ‖(⟨v, memℓp_of_truncate_norm_le hB⟩ : lp (fun _ : ℕ ↦ E) 2)‖ ≤ B := by
  exact lp.norm_le_of_tendsto (F := fun T ↦ truncate T v)
    (f := ⟨v, memℓp_of_truncate_norm_le hB⟩) (Eventually.of_forall hB) (truncate_tendsto v)

/-- The squared ℓ₂ norm of a finite prefix is the sum of its squared coordinate norms. -/
theorem truncate_norm_sq (T : ℕ) (v : ℕ → E) :
    ‖truncate T v‖ ^ 2 = ∑ k ∈ Finset.range T, ‖v k‖ ^ 2 := by
  have heq : truncate T v = ∑ k ∈ Finset.range T, lp.single 2 k (v k) := by
    apply Subtype.ext
    funext k
    simp only [truncate_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
    simp [Finset.sum_pi_single, Finset.mem_range]
  have hp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have h := lp.norm_sum_single (p := (2 : ℝ≥0∞)) (by rw [hp]; exact zero_lt_two)
    v (Finset.range T)
  simpa only [← heq, hp, Real.rpow_two] using h

/-- Increasing the cutoff cannot decrease the ℓ₂ norm of a finite prefix. -/
theorem truncate_norm_mono {T U : ℕ} (hTU : T ≤ U) (v : ℕ → E) :
    ‖truncate T v‖ ≤ ‖truncate U v‖ := by
  apply lp.norm_mono (ne_of_gt zero_lt_two : (2 : ℝ≥0∞) ≠ 0)
  intro k
  by_cases hk : k < T
  · simp [hk, lt_of_lt_of_le hk hTU]
  · simp [hk, norm_nonneg]

/-- Pointwise norm domination between two sequences implies the same inequality
for their finite-prefix ℓ₂ norms, even across different codomains. -/
theorem truncate_norm_le_of_pointwise {E' : Type*} [NormedAddCommGroup E']
    (v : ℕ → E) (w : ℕ → E') (h : ∀ k, ‖v k‖ ≤ ‖w k‖) (T : ℕ) :
    ‖truncate T v‖ ≤ ‖truncate T w‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  by_cases hk : k < T <;> simp [hk, h k]

/-- Taking the norm of each coordinate preserves the ℓ₂ norm of each finite prefix. -/
theorem truncate_norm_norm (v : ℕ → E) (T : ℕ) :
    ‖truncate T (fun k ↦ ‖v k‖)‖ = ‖truncate T v‖ := by
  apply le_antisymm
  · exact truncate_norm_le_of_pointwise _ _ (fun k ↦ by simp) T
  · exact truncate_norm_le_of_pointwise _ _ (fun k ↦ by simp) T

/-- The temporal `ℓ₂` norm of a pair of blocks is at most the sum of the
blockwise temporal norms when the blocks carry the product maximum norm. -/
theorem truncate_pair_norm_le (v : ℕ → Fin 2 → E) (T : ℕ) :
    ‖truncate T v‖ ≤ ‖truncate T (fun k ↦ v k 0)‖ +
      ‖truncate T (fun k ↦ v k 1)‖ := by
  let a : ℕ → ℝ := fun k ↦ ‖v k 0‖
  let b : ℕ → ℝ := fun k ↦ ‖v k 1‖
  calc
    ‖truncate T v‖ ≤ ‖truncate T (a + b)‖ := by
      apply truncate_norm_le_of_pointwise
      intro k
      change ‖v k‖ ≤ |‖v k 0‖ + ‖v k 1‖|
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro i
      fin_cases i
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ ‖truncate T a‖ + ‖truncate T b‖ := by
      rw [truncate_add]
      exact norm_add_le _ _
    _ = _ := by rw [truncate_norm_norm, truncate_norm_norm]

/-- A two-block sequence is square summable if each coordinate sequence is
square summable. -/
theorem memℓp_pair (v : ℕ → Fin 2 → E)
    (h0 : Memℓp (fun k ↦ v k 0) 2) (h1 : Memℓp (fun k ↦ v k 1) 2) : Memℓp v 2 := by
  apply memℓp_of_truncate_norm_le
    (B := ‖(⟨fun k ↦ v k 0, h0⟩ : lp (fun _ : ℕ ↦ E) 2)‖ +
      ‖(⟨fun k ↦ v k 1, h1⟩ : lp (fun _ : ℕ ↦ E) 2)‖)
  intro T
  exact (truncate_pair_norm_le v T).trans (add_le_add
    (truncate_norm_le T (⟨fun k ↦ v k 0, h0⟩ : lp (fun _ : ℕ ↦ E) 2))
    (truncate_norm_le T (⟨fun k ↦ v k 1, h1⟩ : lp (fun _ : ℕ ↦ E) 2)))

section Scalar

variable [NormedSpace ℝ E]

/-- Truncation commutes with pointwise real scalar multiplication. -/
@[simp] theorem truncate_smul (T : ℕ) (a : ℝ) (v : ℕ → E) :
    truncate T (a • v) = a • truncate T v := by
  ext k
  by_cases hk : k < T <;> simp [hk]

end Scalar

end ADMM.UnitCircle.Causal
