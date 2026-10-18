import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6da10abad89cce82febecce

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Proposition 3.1 is `source-facing` for the norm example in the chapter subdifferential theory.
Its owner stack already lives upstream: `is_subgradient_at` is the primitive predicate,
`subdifferential` is the source-facing owner set, and `∂ₛ f(x)` is the continuous-dual
`bridge/view`. The proposition should therefore stay as a direct identification of that existing
owner object, not introduce a parallel wrapper API. -/

-- Proof sketch: unfold `∂ₛ`, simplify `‖0‖ = 0`, and identify the resulting inequality
-- `(‖y‖ : EReal) ≥ g y` for all `y` with the dual-unit-ball condition `‖g‖ ≤ 1`, equivalently
-- `g ∈ closedBall (0 : StrongDual ℝ E) 1`.
/-  Helper for Proposition 3.1: membership in the norm subdifferential at the origin is exactly
the pointwise support inequality `g y ≤ ‖y‖`. -/

private lemma recovered_0
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ∀ y : E, g y ≤ ‖y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm") (g := g)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E))) :
    ∀ y : E, |g y| ≤ ‖y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero") (g := g) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_of_norm_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_of_norm_le_one") (g := g) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_1.0.mem_strongDualSubdifferential_norm_zero_of_norm_le_one") <;> assumption

#print axioms recovered_2

theorem recovered_3 :
    ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) =
      closedBall (0 : StrongDual ℝ E) 1 := by
  first
  | exact _root_.strongDualSubdifferential_norm_zero_eq_closedBall
  | solve | apply _root_.strongDualSubdifferential_norm_zero_eq_closedBall <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ‖g‖ ≤ 1 := by
  first
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff
  | exact _root_.mem_strongDualSubdifferential_norm_zero_iff (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential_norm_zero_iff <;> assumption

#print axioms recovered_4
end



end Recovery_F_b6da10abad89cce82febecce
