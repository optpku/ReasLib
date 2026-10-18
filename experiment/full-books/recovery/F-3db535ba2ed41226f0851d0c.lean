import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3db535ba2ed41226f0851d0c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Theorem 3.14 is a `source-facing` theorem in the chapter convex-analysis API. Its owner
declarations are already the chapter/project primitives `effective_domain`, `is_subgradient_at`,
and `subdifferential`, so this file contributes only the positive-scaling calculus theorems. -/
recall effective_domain
recall is_subgradient_at
recall subdifferential
recall mem_subdifferential

-- Proof sketch: for `α > 0`, multiplication by `(α : EReal)` is order-preserving and sends `⊤`
-- to `⊤`, so `((α : EReal) * f x) < ⊤` holds exactly when `f x < ⊤`. Extensionality on points
-- then gives equality of the two effective domains.
/-  Helper for Theorem 3.14: positive real scaling preserves the effective domain of an
extended-real-valued function. -/

private theorem recovered_0 {E : Type u} (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    effective_domain (fun x ↦ (α : EReal) * f x) = effective_domain f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.effective_domain_pos_real_mul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.effective_domain_pos_real_mul") (E := E) (f := f) (α := α) (hα := hα)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.effective_domain_pos_real_mul") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    (f : E → EReal) (α : ℝ) (hα : 0 < α) {x y : E} {g : Module.Dual ℝ E} :
    ((α : EReal) * f y ≥ (α : EReal) * f x + (g (y - x) : EReal)) ↔
      f y ≥ f x + ((((α⁻¹ • g) (y - x) : ℝ) : EReal)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.supportInequality_pos_real_mul_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.supportInequality_pos_real_mul_iff") (f := f) (α := α) (hα := hα) (x := x) (y := y) (g := g)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14.0.supportInequality_pos_real_mul_iff") <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (α : ℝ) (hα : 0 < α) (x : E) (g : Module.Dual ℝ E) :
    g ∈ ∂ (((α : EReal) • f))(x) ↔ α⁻¹ • g ∈ ∂ f(x) := by
  first
  | exact _root_.mem_subdifferential_pos_real_mul_iff
  | exact _root_.mem_subdifferential_pos_real_mul_iff (f := f) (α := α) (hα := hα) (x := x) (g := g)
  | solve | apply _root_.mem_subdifferential_pos_real_mul_iff <;> assumption

#print axioms recovered_2

theorem recovered_3 (f : E → EReal) (α : ℝ) (hα : 0 < α) (x : E) :
    ∂ (((α : EReal) • f))(x) = α • ∂ f(x) := by
  first
  | exact _root_.subdifferential_pos_real_mul
  | exact _root_.subdifferential_pos_real_mul (f := f) (α := α) (hα := hα) (x := x)
  | solve | apply _root_.subdifferential_pos_real_mul <;> assumption

#print axioms recovered_3
end



end Recovery_F_3db535ba2ed41226f0851d0c
