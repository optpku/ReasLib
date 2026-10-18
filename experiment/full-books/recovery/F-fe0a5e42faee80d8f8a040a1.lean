import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fe0a5e42faee80d8f8a040a1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDual toDual_apply_apply)
open scoped Gradient RealInnerProductSpace

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 3.18 is `source-facing`, but its owner notions already exist upstream: the dual
normal cone `normal_cone` from Definition 3.3 and the composite stationary predicate
`is_stationary_point` from Definition 3.17. This file therefore keeps only the constrained
specialization together with the Euclidean `bridge/view` theorem that rewrites owner
normal-cone membership into the textbook variational inequality. -/

recall is_stationary_point
recall normal_cone

/-  Definition 3.18: constrained stationarity is the specialization of the composite stationary
predicate from Definition 3.17 to the indicator term `δ_C`. -/

def recovered_0 (f : E → ℝ) (C : Set E) (x : E) : Prop :=
  is_stationary_point (fun y ↦ (f y : EReal)) (extendedIndicator C) x


example : @recovered_0 = @_root_.is_stationary_point_on := rfl
#print axioms recovered_0

private theorem recovered_1 (f : E → ℝ) (C : Set E) (x : E) :
    (-toDual ℝ E (∇ f x) : Module.Dual ℝ E) ∈ normal_cone C x ↔
      x ∈ C ∧ ∀ y ∈ C, ⟪∇ f x, y - x⟫ ≥ (0 : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_18.0.neg_gradient_mem_normal_cone_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_18.0.neg_gradient_mem_normal_cone_iff") (f := f) (C := C) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_18.0.neg_gradient_mem_normal_cone_iff") <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (f : E → ℝ) (C : Set E) (x : E) :
    is_stationary_point_on f C x ↔
      DifferentiableAt ℝ f x ∧
        (-toDual ℝ E (∇ f x) : Module.Dual ℝ E) ∈ normal_cone C x := by
  first
  | exact _root_.is_stationary_point_on_iff
  | exact _root_.is_stationary_point_on_iff (f := f) (C := C) (x := x)
  | solve | apply _root_.is_stationary_point_on_iff <;> assumption

#print axioms recovered_2

theorem recovered_3 (f : E → ℝ) (C : Set E) (x : E) :
    is_stationary_point_on f C x ↔
      DifferentiableAt ℝ f x ∧ x ∈ C ∧ ∀ y ∈ C, ⟪∇ f x, y - x⟫ ≥ (0 : ℝ) := by
  first
  | exact _root_.is_stationary_point_on_iff_forall_inner_nonneg
  | exact _root_.is_stationary_point_on_iff_forall_inner_nonneg (f := f) (C := C) (x := x)
  | solve | apply _root_.is_stationary_point_on_iff_forall_inner_nonneg <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_fe0a5e42faee80d8f8a040a1
