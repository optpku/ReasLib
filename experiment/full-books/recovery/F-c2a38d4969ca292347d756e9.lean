import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c2a38d4969ca292347d756e9

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

/- Domain sampling for Example 6.10:
- `source-facing`: the shifted scalar penalty `hardThresholdPenalty` and its proximal
  hard-thresholding formula.
- `core/canonical`: Chapter 2's `l0Indicator`, Chapter 6's `prox[...]`, and the hard-thresholding
  owner `𝓗[...]`.
- `bridge/view`: the identity relating `hardThresholdPenalty` to the weighted scalar `l0Indicator`.

The Chapter 2 summation theorem `hammingNorm_eq_sum_l0Indicator` already owns the finite
coordinatewise `ℓ₀` decomposition, so this file should not keep a second weighted wrapper around
that same owner statement. -/

/-  The shifted scalar penalty `J`, written directly in the `EReal` codomain used by `prox`,
as the weighted nonzero indicator shifted by the constant `λ`. -/

noncomputable def recovered_0 (lam : ℝ) : ℝ → EReal :=
  fun t ↦ -lam + lam * l0Indicator t

-- Proof sketch: evaluating `hardThresholdPenalty` at `t` is exactly its defining shifted
-- weighted-indicator formula.
/-  Evaluating `hardThresholdPenalty` expands to the shifted weighted scalar `ℓ₀` penalty. -/

example : @recovered_0 = @_root_.hardThresholdPenalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (lam t : ℝ) :
    hardThresholdPenalty lam t = (lam * l0Indicator t - lam : EReal) := by
  first
  | exact _root_.hardThresholdPenalty_apply
  | exact _root_.hardThresholdPenalty_apply (lam := lam) (t := t)
  | solve | apply _root_.hardThresholdPenalty_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (lam : ℝ) :
    hardThresholdPenalty lam 0 = (-lam : EReal) := by
  first
  | exact _root_.hardThresholdPenalty_zero
  | exact _root_.hardThresholdPenalty_zero (lam := lam)
  | solve | apply _root_.hardThresholdPenalty_zero <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 (lam : ℝ) {t : ℝ} (ht : t ≠ 0) :
    hardThresholdPenalty lam t = 0 := by
  first
  | exact _root_.hardThresholdPenalty_of_ne_zero
  | exact _root_.hardThresholdPenalty_of_ne_zero (lam := lam) (t := t) (ht := ht)
  | solve | apply _root_.hardThresholdPenalty_of_ne_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 (lam : ℝ) :
    prox[fun t : ℝ ↦ (lam * l0Indicator t : EReal)] =
      prox[hardThresholdPenalty lam] := by
  first
  | exact _root_.prox_mul_l0Indicator_eq_hardThresholdPenalty
  | exact _root_.prox_mul_l0Indicator_eq_hardThresholdPenalty (lam := lam)
  | solve | apply _root_.prox_mul_l0Indicator_eq_hardThresholdPenalty <;> assumption

#print axioms recovered_4

private theorem recovered_5 (lam s : ℝ) :
    proximal_objective (hardThresholdPenalty lam) s 0 =
      (((1 / 2 : ℝ) * s ^ (2 : ℕ) - lam : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_zero") (lam := lam) (s := s)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_zero") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (lam s : ℝ) (hs : s ≠ 0) :
    proximal_objective (hardThresholdPenalty lam) s s = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_self_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_self_of_ne_zero") (lam := lam) (s := s) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_at_self_of_ne_zero") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (lam s t : ℝ) (ht : t ≠ 0) :
    proximal_objective (hardThresholdPenalty lam) s t =
      ((((1 / 2 : ℝ) * ‖t - s‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_of_ne_zero") (lam := lam) (s := s) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.proximal_objective_hardThresholdPenalty_of_ne_zero") <;> assumption

#print axioms recovered_7

private theorem recovered_8
    (lam s : ℝ) (hlam : 0 ≤ lam) (hs : |s| < Real.sqrt (2 * lam)) :
    (1 / 2 : ℝ) * s ^ (2 : ℕ) - lam < 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_neg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_neg") (lam := lam) (s := s) (hlam := hlam) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_neg") <;> assumption

#print axioms recovered_8

private theorem recovered_9
    (lam s : ℝ) (hlam : 0 ≤ lam) (hs : Real.sqrt (2 * lam) < |s|) :
    0 < (1 / 2 : ℝ) * s ^ (2 : ℕ) - lam := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_pos")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_pos") (lam := lam) (s := s) (hlam := hlam) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_pos") <;> assumption

#print axioms recovered_9

private theorem recovered_10
    (lam s : ℝ) (hlam : 0 ≤ lam) (hs : |s| = Real.sqrt (2 * lam)) :
    (1 / 2 : ℝ) * s ^ (2 : ℕ) - lam = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_eq_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_eq_zero") (lam := lam) (s := s) (hlam := hlam) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_10.0.zero_candidate_objective_eq_zero") <;> assumption

#print axioms recovered_10

theorem recovered_11 (lam : ℝ) (hlam : 0 ≤ lam) (s : ℝ) :
    prox[hardThresholdPenalty lam] s = 𝓗[Real.sqrt (2 * lam)] s := by
  first
  | exact _root_.prox_hardThresholdPenalty_eq_hardThresholding
  | exact _root_.prox_hardThresholdPenalty_eq_hardThresholding (lam := lam) (hlam := hlam) (s := s)
  | solve | apply _root_.prox_hardThresholdPenalty_eq_hardThresholding <;> assumption

#print axioms recovered_11



end Recovery_F_c2a38d4969ca292347d756e9
