import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_609612e788974286bf7e899c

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

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 3.1 is a `bridge/view` item in the chapter subdifferential API. The owner declaration
is `subdifferential : Set (Module.Dual ℝ E)` from Definition 3.2, while the closedness statement
in this theorem lives on the topologized continuous-dual view. Owner-level convexity already lives
in `convex_subdifferential`, so the only primitive
data here is the canonical preimage of `subdifferential` along
`StrongDual ℝ E → Module.Dual ℝ E`; membership lemmas are derived API. -/
recall subdifferential
recall convex_subdifferential

/-  The continuous-dual view of `subdifferential f x`, obtained by restricting the chapter's
source-facing subdifferential along the canonical coercion `StrongDual ℝ E → Module.Dual ℝ E`. -/

abbrev recovered_0 (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  ((↑) : StrongDual ℝ E → Module.Dual ℝ E) ⁻¹' ∂ f(x)


example : @recovered_0 = @_root_.strongDualSubdifferential := rfl
#print axioms recovered_0

/-  Membership in `strongDualSubdifferential f x` means that the underlying algebraic-dual
functional belongs to the owner subdifferential `subdifferential f x`. -/

@[simp] theorem recovered_1
    {f : E → EReal} {x : E} {g : StrongDual ℝ E} :
    g ∈ ∂ₛ f(x) ↔ (g : Module.Dual ℝ E) ∈ ∂ f(x) := by
  first
  | exact _root_.mem_strongDualSubdifferential
  | exact _root_.mem_strongDualSubdifferential (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (f : E → EReal) (x y : E) :
    IsClosed {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.isClosed_subgradientSupportHalfspace")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.isClosed_subgradientSupportHalfspace") (f := f) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.isClosed_subgradientSupportHalfspace") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) :
    ∂ₛ f(x) = ⋂ y : E, {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_eq_iInter_supportHalfspaces")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_eq_iInter_supportHalfspaces") (f := f) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_eq_iInter_supportHalfspaces") <;> assumption

#print axioms recovered_3

private lemma recovered_4
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] Module.Dual ℝ E) ⁻¹' ∂ f(x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_linearPreimage")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_linearPreimage") (f := f) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1.0.strongDualSubdifferential_linearPreimage") <;> assumption

#print axioms recovered_4

theorem recovered_5 (f : E → EReal) (x : E) :
    IsClosed (∂ₛ f(x)) := by
  first
  | exact _root_.isClosed_subdifferential
  | exact _root_.isClosed_subdifferential (f := f) (x := x)
  | solve | apply _root_.isClosed_subdifferential <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : E → EReal) (x : E) :
    Convex ℝ (∂ₛ f(x)) := by
  first
  | exact _root_.convex_strongDualSubdifferential
  | exact _root_.convex_strongDualSubdifferential (f := f) (x := x)
  | solve | apply _root_.convex_strongDualSubdifferential <;> assumption

#print axioms recovered_6
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-  In finite dimensions, every algebraic functional is continuous, so the strong-dual view of
`subdifferential f x` is exactly its image under the canonical equivalence
`LinearMap.toContinuousLinearMap`. -/

theorem recovered_7
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
        ∂ f(x) := by
  first
  | exact _root_.strongDualSubdifferential_eq_image_subdifferential
  | exact _root_.strongDualSubdifferential_eq_image_subdifferential (f := f) (x := x)
  | solve | apply _root_.strongDualSubdifferential_eq_image_subdifferential <;> assumption

#print axioms recovered_7
end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  The Euclidean/vector-side view of `subdifferential f x`, obtained by transporting the Chapter
3 strong-dual bridge `strongDualSubdifferential f x` back to vectors through the Riesz map. This
is a `bridge/view` API; `subdifferential` remains the owner abstraction. -/

abbrev recovered_8 (f : E → EReal) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' strongDualSubdifferential f x

/-  Membership in `euclideanSubdifferential f x` is definitionally membership of the corresponding
Riesz functional in `strongDualSubdifferential f x`. -/

example : @recovered_8 = @_root_.euclideanSubdifferential := rfl
#print axioms recovered_8

@[simp] theorem recovered_9
    {f : E → EReal} {x z : E} :
    z ∈ euclideanSubdifferential f x ↔
      toDualMap ℝ E z ∈ strongDualSubdifferential f x := by
  first
  | exact _root_.mem_euclideanSubdifferential_iff
  | exact _root_.mem_euclideanSubdifferential_iff (f := f) (x := x) (z := z)
  | solve | apply _root_.mem_euclideanSubdifferential_iff <;> assumption

#print axioms recovered_9
end



end Recovery_F_609612e788974286bf7e899c
