import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_61b72d3c0ba2033db7648504







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}

/- `prompt_add/` is absent in this workspace, so the owner selection is sampled directly from the
nearby optimization files.

This item is `source-facing`: it introduces the two-block objective `H(x, z) = h₁(x) + h₂(z)`
together with the affine equality constraint `A x + B z = c`. Domain sampling from the nearby
split-model files shows that the best owner abstraction for the product-space sum is already
upstream: Chapter 10's `composite_model_objective`. Accordingly, this file keeps the Chapter 15
surface owner `H[h₁, h₂]`, but refines it to a thin specialization of that canonical additive
owner on `X × Z`. The genuinely new source-facing data then remain the affine feasible set, the
constrained infimum value, and the Chapter 15 regularity bundle. The matrix notation from the text
is represented canonically by linear maps `A : X →ₗ[𝕜] Y` and `B : Z →ₗ[𝕜] Y`; only the later
regularity bundle remains specialized to `ℝ`, where convexity and lower-semicontinuity live. -/

/-  The two-block objective `H(x, z) = h₁(x) + h₂(z)` appearing in the ADMM primal problem. -/

abbrev recovered_0 (h₁ : X → EReal) (h₂ : Z → EReal) : X × Z → EReal :=
  composite_model_objective (h₁ ∘ Prod.fst) (h₂ ∘ Prod.snd)

/- Textbook notation for the ADMM primal objective `H`. -/

example : @recovered_0 = @_root_.admm_objective := rfl
#print axioms recovered_0

-- Proof sketch: unfold `admm_objective`; evaluation at `(x, z)` is exactly the defining sum
-- `h₁ x + h₂ z`.
/-  Evaluating the ADMM objective at `(x, z)` gives `h₁(x) + h₂(z)`. -/

@[simp] theorem recovered_1
    (h₁ : X → EReal) (h₂ : Z → EReal) (x : X) (z : Z) :
    H[h₁, h₂] (x, z) = h₁ x + h₂ z := by
  first
  | exact _root_.admm_objective_apply
  | exact _root_.admm_objective_apply (h₁ := h₁) (h₂ := h₂) (x := x) (z := z)
  | solve | apply _root_.admm_objective_apply <;> assumption

#print axioms recovered_1
end

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable {𝕜 : Type*} [Semiring 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommMonoid Z] [Module 𝕜 Z]
variable [AddCommMonoid Y] [Module 𝕜 Y]

/-  The affine feasible set for the ADMM constraint `A x + B z = c`. -/

def recovered_2
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : Set (X × Z) :=
  {xz | A xz.1 + B xz.2 = c}

-- Proof sketch: unfold `admm_feasible_set`; membership of `(x, z)` is exactly the affine
-- constraint equation `A x + B z = c`.
/-  A pair `(x, z)` is feasible for the ADMM problem exactly when `A x + B z = c`. -/

example : @recovered_2 = @_root_.admm_feasible_set := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) (x : X) (z : Z) :
    (x, z) ∈ admm_feasible_set A B c ↔ A x + B z = c := by
  first
  | exact _root_.mem_admm_feasible_set
  | exact _root_.mem_admm_feasible_set (A := A) (B := B) (c := c) (x := x) (z := z)
  | solve | apply _root_.mem_admm_feasible_set <;> assumption

#print axioms recovered_3

def recovered_4
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) : EReal :=
  sInf (Set.range (constrained_problem_objective
    (H[h₁, h₂]) (admm_feasible_set A B c)))

/- Textbook notation for the ADMM primal optimal value `H_opt`. -/

example : @recovered_4 = @_root_.admm_problem_value := rfl
#print axioms recovered_4

/-  The ADMM primal optimal value is the infimum of the constrained objective values. -/

theorem recovered_5
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[𝕜] Y) (B : Z →ₗ[𝕜] Y) (c : Y) :
    H_opt[h₁, h₂; A, B, c] =
      sInf (Set.range (constrained_problem_objective
        (H[h₁, h₂]) (admm_feasible_set A B c))) := by
  first
  | exact _root_.admm_problem_value_eq_sInf
  | exact _root_.admm_problem_value_eq_sInf (h₁ := h₁) (h₂ := h₂) (A := A) (B := B) (c := c)
  | solve | apply _root_.admm_problem_value_eq_sInf <;> assumption

#print axioms recovered_5
end

section

variable {X : Type u} {Z : Type v}
variable [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
variable [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]

/-  Auxiliary Chapter 15 assumption package: both ADMM block objectives are proper, closed, and
convex. This is used downstream as a reusable hypothesis bundle, not as the source-facing primal
problem owner from Definition 15.1. -/

end


end


end Recovery_F_61b72d3c0ba2033db7648504
