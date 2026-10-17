import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9b8dae98f16f5651b0fe9c72

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/- Example 6.2 is `source-facing` in the scalar proximal-operator API. The owner abstraction is
`prox[...]` from Definition 6.1. Its nontrivial scalar penalties are already owned upstream by the
Chapter 6 declaration `hardThresholdPenalty` together with the Chapter 2 owner `l0Indicator`; this
file now uses that `EReal`-valued owner directly rather than keeping parallel lifted copies. -/

/- Example 6.2 (1): the zero penalty is the specialization `c = 0` of Proposition 6.2.1. -/
recall prox_const_eq_singleton

-- Proof sketch: this is exactly the owner-level hard-thresholding computation from Example 6.10.
/- Example 6.2 (2): if `0 ≤ λ`, then the proximal mapping of the negative origin spike returns
`{0}` below the threshold `√(2 λ)`, `{x}` above the threshold, and both points at the tie case.
This exact source-facing proximal formula is already owned by Example 6.10's canonical theorem
`prox_hardThresholdPenalty_eq_hardThresholding`, so this file reuses that theorem directly rather
than keeping a duplicate renamed wrapper. -/
recall prox_hardThresholdPenalty_eq_hardThresholding


private theorem recovered_0 (lam : ℝ) :
    proximal_objective (hardThresholdPenalty (-lam)) 0 0 = (lam : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_origin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_origin") (lam := lam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_origin") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    (lam : ℝ) {u : ℝ} (hu : u ≠ 0) :
    proximal_objective (hardThresholdPenalty (-lam)) 0 u =
      ((((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero_of_ne_zero") (lam := lam) (u := u) (hu := hu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero_of_ne_zero") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (lam x : ℝ) (hx : x ≠ 0) :
    proximal_objective (hardThresholdPenalty (-lam)) x x = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_self")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_self") (lam := lam) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_self") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (lam x : ℝ) :
    proximal_objective (hardThresholdPenalty (-lam)) x 0 =
      (((lam + (1 / 2 : ℝ) * x ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_at_zero") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (lam x y : ℝ) (hy : y ≠ 0) :
    proximal_objective (hardThresholdPenalty (-lam)) x y =
      ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_of_ne_zero") (lam := lam) (x := x) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_2.0.proximal_objective_positive_origin_spike_of_ne_zero") <;> assumption

#print axioms recovered_4

theorem recovered_5 (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    prox[hardThresholdPenalty (-lam)] x = if x = 0 then ∅ else {x} := by
  first
  | exact _root_.prox_positive_origin_spike_eq_piecewise
  | exact _root_.prox_positive_origin_spike_eq_piecewise (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_positive_origin_spike_eq_piecewise <;> assumption

#print axioms recovered_5
end



end Recovery_F_9b8dae98f16f5651b0fe9c72
