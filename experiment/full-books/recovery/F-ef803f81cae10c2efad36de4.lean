import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ef803f81cae10c2efad36de4

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-
Proposition 5.16 is `source-facing`: it records the strong-convexity modulus of the concrete
extended-real-valued ball-pen function from Example 5.29 on Euclidean `ℝ^n`. The Chapter 4
function `negative_sqrt_one_sub_norm_sq_extension` already provides the source-specified owner, so
this file states the proposition directly for that owner using the Chapter 5 source-facing
predicate `is_strongly_convex_function`.
-/

-- Proof sketch: use Proposition 4.19's explicit extended-real-valued owner and verify the
-- defining segment inequality on its effective domain `{x : E | ‖x‖ ≤ 1}`, where the function
-- agrees with `x ↦ -√(1 - ‖x‖²)`. The source-facing strong-convexity class then packages the
-- convex effective domain, the no-`⊥` property, and the modulus `1`.
/-  Helper for Proposition 5.16: the ball-pen extension never takes the value `-∞`. -/

private theorem recovered_0 (x : E) :
    (negative_sqrt_one_sub_norm_sq_extension : E → EReal) x ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.negativeSqrtOneSubNormSqExtension_neBot")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.negativeSqrtOneSubNormSqExtension_neBot") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.negativeSqrtOneSubNormSqExtension_neBot") <;> assumption

#print axioms recovered_0

private theorem recovered_1 {x : E} :
    x ∈ effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) ↔
      x ∈ Metric.closedBall (0 : E) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.memEffectiveDomain_negativeSqrtOneSubNormSqExtension_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.memEffectiveDomain_negativeSqrtOneSubNormSqExtension_iff") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.memEffectiveDomain_negativeSqrtOneSubNormSqExtension_iff") <;> assumption

#print axioms recovered_1

private theorem recovered_2 :
    effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) =
      Metric.closedBall (0 : E) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.effectiveDomain_negativeSqrtOneSubNormSqExtension")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.effectiveDomain_negativeSqrtOneSubNormSqExtension") <;> assumption

#print axioms recovered_2

private theorem recovered_3 :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenShiftedProfile_convexOn")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenShiftedProfile_convexOn") <;> assumption

#print axioms recovered_3

private theorem recovered_4 :
    MonotoneOn (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) (Set.Icc (0 : ℝ) 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenShiftedProfile_monotoneOn")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenShiftedProfile_monotoneOn") <;> assumption

#print axioms recovered_4

private theorem recovered_5 :
    StrongConvexOn (Metric.closedBall (0 : E) 1) 1
      (fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenStrongConvexOnClosedBall")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16.0.ballPenStrongConvexOnClosedBall") <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    is_strongly_convex_function (negative_sqrt_one_sub_norm_sq_extension : E → EReal) 1 := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function <;> assumption

#print axioms recovered_6

@[simp] theorem recovered_7 {x : E} :
    x ∈ effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) ↔
      x ∈ Metric.closedBall (0 : E) 1 := by
  first
  | exact _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension
  | exact _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension (x := x)
  | solve | apply _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) =
      Metric.closedBall (0 : E) 1 := by
  first
  | exact _root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension
  | solve | apply _root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    StrongConvexOn (Metric.closedBall (0 : E) 1) 1
      (fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall <;> assumption

#print axioms recovered_9
end



end Recovery_F_ef803f81cae10c2efad36de4
