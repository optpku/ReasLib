import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_7
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_260a837fc1b54b02d744b18a

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

/- `prompt_add/` is absent in this workspace, so the owner-abstraction review is done against
mathlib and nearby project files. Domain sampling against the closest project recurrences,
`Chap10/Lemma_10_70`, `Chap13/Lemma_13_13`, and the chapter-wide positive-parameter owner
`PosReal` from `Chap06/Definition_6_7` shows the intended split:
- the public source-facing owner remains the plain sequence `a : ℕ → ℝ`;
- the step inequality remains theorem-level input rather than being packaged into a wrapper; and
- genuinely positive scalar data such as the recurrence constant belongs in `PosReal`, not in a
  raw real parameter plus a separate positivity proof.
This item is therefore kept `source-facing`, with the two independent conclusions split into
atomic lemmas. -/

variable {a : ℕ → ℝ} {γ : PosReal}

variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)

/-  Helper for Lemma 11.7: the number of halving steps among the first `m` transitions. -/

abbrev recovered_0 (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a (k + 1) ≤ a k / 2).card

/-  Helper for Lemma 11.7: the number of strict-half-ratio steps among the first `m`
transitions. -/

example : @recovered_0 = @_root_.QuadraticStepRecurrence.halvingCount := rfl
#print axioms recovered_0
abbrev halvingCount := @recovered_0

abbrev recovered_1 (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a k / 2 < a (k + 1)).card

/-  Helper for Lemma 11.7: the quadratic recurrence makes the sequence antitone. -/

example : @recovered_1 = @_root_.QuadraticStepRecurrence.strictHalfRatioCount := rfl
#print axioms recovered_1
abbrev strictHalfRatioCount := @recovered_1

lemma recovered_2
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2) :
    Antitone a := by
  exact _root_.QuadraticStepRecurrence.quadratic_step_recurrence_antitone (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep

#print axioms recovered_2

private lemma recovered_3 (m : ℕ) :
    halvingCount a (m + 1) =
      halvingCount a m + if a (m + 1) ≤ a m / 2 then 1 else 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_succ")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_succ") (m := m)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_succ") <;> assumption

#print axioms recovered_3

private lemma recovered_4 (m : ℕ) :
    strictHalfRatioCount a (m + 1) =
      strictHalfRatioCount a m + if a m / 2 < a (m + 1) then 1 else 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.strictHalfRatioCount_succ")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.strictHalfRatioCount_succ") (m := m)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.strictHalfRatioCount_succ") <;> assumption

#print axioms recovered_4

private lemma recovered_5 (m : ℕ) :
    halvingCount a m + strictHalfRatioCount a m = m := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_add_strictHalfRatioCount_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_add_strictHalfRatioCount_eq") (m := m)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.halvingCount_add_strictHalfRatioCount_eq") <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (k : ℕ)
    (hak : 0 < a k)
    (hak_succ : 0 < a (k + 1))
    (hhalf : a k / 2 < a (k + 1)) :
    1 / (2 * (γ : ℝ)) ≤ 1 / a (k + 1) - 1 / a k := by
  exact _root_.QuadraticStepRecurrence.reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep k hak hak_succ hhalf

#print axioms recovered_6

lemma recovered_7
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (m : ℕ) :
    a m ≤ ((1 / 2 : ℝ) ^ halvingCount a m) * a 0 := by
  exact _root_.QuadraticStepRecurrence.geometric_prefix_bound_of_halving_count (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep m

#print axioms recovered_7

lemma recovered_8
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)
    (m : ℕ) (hm_pos : 0 < a m) :
    (strictHalfRatioCount a m : ℝ) / (2 * (γ : ℝ)) ≤ 1 / a m - 1 / a 0 := by
  exact _root_.QuadraticStepRecurrence.reciprocal_prefix_bound_of_strict_half_ratio_count (γ := (γ : ℝ)) (PosReal.coe_pos γ) hstep m hm_pos

#print axioms recovered_8

private lemma recovered_9 {h r m : ℕ} (hsum : h + r = m) :
    ((m : ℝ) / 2 ≤ h) ∨ ((m : ℝ) / 2 ≤ r) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.half_count_dichotomy_of_partition")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.half_count_dichotomy_of_partition") (h := h) (r := r) (m := m) (hsum := hsum)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.half_count_dichotomy_of_partition") <;> assumption

#print axioms recovered_9

private lemma recovered_10
    {a0 : ℝ} (ha0 : 0 ≤ a0) {h m : ℕ}
    (hhalf : ((m : ℝ) / 2 ≤ h)) :
    ((1 / 2 : ℝ) ^ h) * a0 ≤ ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.geometric_branch_le_target_of_halving_count")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.geometric_branch_le_target_of_halving_count") (a0 := a0) (ha0 := ha0) (h := h) (m := m) (hhalf := hhalf)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.geometric_branch_le_target_of_halving_count") <;> assumption

#print axioms recovered_10

private lemma recovered_11
    {x : ℝ} (hx : 0 < x) {r m : ℕ} (hm : 1 ≤ m)
    (hhalf : ((m : ℝ) / 2 ≤ r))
    (hrecip : (r : ℝ) / (2 * (γ : ℝ)) ≤ 1 / x) :
    x ≤ 4 * (γ : ℝ) / (m : ℝ) := by
  exact (recoveryPrivate% "_private.ReasLib.Analysis.Optimization.QuadraticStepRecurrence.0.QuadraticStepRecurrence.sublinear_branch_le_target_of_strict_half_ratio_count") (γ := (γ : ℝ)) (PosReal.coe_pos γ) hx hm hhalf hrecip

#print axioms recovered_11

lemma recovered_12
    {a0 : ℝ} (ha0 : 0 < a0) (ε : PosReal) {m : ℕ}
    (hlog :
      (2 / Real.log 2) * (Real.log a0 + Real.log (1 / (ε : ℝ))) ≤ (m : ℝ)) :
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε := by
  first
  | exact _root_.geometric_term_le_epsilon_of_log_bound
  | exact _root_.geometric_term_le_epsilon_of_log_bound (a0 := a0) (ha0 := ha0) (ε := ε) (m := m) (hlog := hlog)
  | solve | apply _root_.geometric_term_le_epsilon_of_log_bound <;> assumption

#print axioms recovered_12
include ha_nonneg hstep

/-  Lemma 11.7 (1): if a nonnegative scalar sequence satisfies
`a k - a (k + 1) ≥ (1 / γ) * a (k + 1)^2` for every `k` and some positive `γ`, then for every
`n ≥ 2` one has
`a n ≤ max {((1 / 2)^((n - 1) / 2)) * a 0, 4γ / (n - 1)}`. -/

lemma recovered_13
    {n : ℕ} (hn : 2 ≤ n) :
    a n ≤
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * (γ : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  exact _root_.QuadraticStepRecurrence.le_max_geometric_or_sublinear (γ := (γ : ℝ)) (PosReal.coe_pos γ) ha_nonneg hstep hn

#print axioms recovered_13

lemma recovered_14
    (ε : PosReal)
    {n : ℕ}
    (hn :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) +
        1 ≤
        (n : ℝ)) :
    a n ≤ ε := by
  first
  | exact _root_.nonnegative_sequence_le_epsilon_of_quadratic_step_recurrence
  | exact _root_.nonnegative_sequence_le_epsilon_of_quadratic_step_recurrence (ε := ε) (n := n) (hn := hn)
  | solve | apply _root_.nonnegative_sequence_le_epsilon_of_quadratic_step_recurrence <;> assumption

#print axioms recovered_14
end


end


end Recovery_F_260a837fc1b54b02d744b18a
