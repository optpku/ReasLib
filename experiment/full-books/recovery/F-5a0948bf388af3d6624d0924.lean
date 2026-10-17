import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5a0948bf388af3d6624d0924

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Theorem 4.1 is `source-facing` in the chapter conjugacy API. Its primitive notions are the
owner declarations `is_convex_function` from Definition 2.6 and `conjugate_function` from
Definition 4.1; the canonical `bridge/view` owner is `conjugate_function_primal`, which
specializes the dual-space conjugate to the primal inner-product space through `toDualMap`
without reintroducing a local lambda wrapper. -/
recall conjugate_function_primal

/-  Helper for Theorem 4.1: rewrite the primal Fenchel conjugate as the pointwise supremum of its
affine pairing slices. -/

private lemma recovered_0 (f : E → EReal) :
    f∗ = fun y ↦ ⨆ x : E, ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.conjugateFunctionPrimal_eq_iSupAffinePieces")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.conjugateFunctionPrimal_eq_iSupAffinePieces") (f := f)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.conjugateFunctionPrimal_eq_iSupAffinePieces") <;> assumption

#print axioms recovered_0

private lemma recovered_1 (c : EReal) :
    is_convex_function (fun _ : E ↦ c) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.isConvexFunction_erealConst")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.isConvexFunction_erealConst") (c := c)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.isConvexFunction_erealConst") <;> assumption

#print axioms recovered_1

private lemma recovered_2 (x : E) (c : ℝ) :
    LowerSemicontinuous
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) ∧
      is_convex_function
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingSubReal_closed_and_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingSubReal_closed_and_convex") (x := x) (c := c)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingSubReal_closed_and_convex") <;> assumption

#print axioms recovered_2

private lemma recovered_3 (f : E → EReal) (x : E) :
    LowerSemicontinuous (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) ∧
      is_convex_function (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingMinusValue_closed_and_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingMinusValue_closed_and_convex") (f := f) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1.0.affinePairingMinusValue_closed_and_convex") <;> assumption

#print axioms recovered_3

theorem recovered_4 (f : E → EReal) :
    LowerSemicontinuous (f∗) ∧ is_convex_function (f∗) := by
  first
  | exact _root_.conjugate_function_closed_and_convex
  | exact _root_.conjugate_function_closed_and_convex (f := f)
  | solve | apply _root_.conjugate_function_closed_and_convex <;> assumption

#print axioms recovered_4

theorem recovered_5 (f : E → EReal) :
    LowerSemicontinuous (f∗) := by
  first
  | exact _root_.conjugate_function_lowerSemicontinuous
  | exact _root_.conjugate_function_lowerSemicontinuous (f := f)
  | solve | apply _root_.conjugate_function_lowerSemicontinuous <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : E → EReal) :
    is_convex_function (f∗) := by
  first
  | exact _root_.conjugate_function_convex
  | exact _root_.conjugate_function_convex (f := f)
  | solve | apply _root_.conjugate_function_convex <;> assumption

#print axioms recovered_6
end



end Recovery_F_5a0948bf388af3d6624d0924
