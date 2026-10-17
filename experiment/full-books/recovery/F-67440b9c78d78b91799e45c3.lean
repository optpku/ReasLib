import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_67440b9c78d78b91799e45c3





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m p : ℕ}

local notation "inequalitySpace" => EuclideanSpace ℝ (Fin m)
local notation "equalitySpace" => EuclideanSpace ℝ (Fin p)
local notation "perturbationSpace" =>
  inequalitySpace × equalitySpace

/- Lemma 3.4 is `source-facing` in the perturbation-value-function API. Its
`core/canonical` owner declarations are the Chapter 2 convexity predicate
`is_convex_function` and the partial-minimization theorem
`partial_infimum_is_convex_function`. This file keeps only the source-facing
feasible-set and value-function constructions, with the membership/evaluation
facts exposed as derived simp lemmas. -/

/-  The feasible set for the perturbation parameter `(u, t)` consists of the points of `X`
satisfying the coordinatewise inequality constraints `g i x ≤ u i` and the affine equality
constraint `A x + b = t`. -/

def recovered_0 (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) : Set E :=
  {x | x ∈ X ∧ (∀ i : Fin m, g i x ≤ (u i : EReal)) ∧ A x + b = t}

-- Proof sketch: unfold `value_function_feasible_set`; membership is exactly the conjunction of
-- belonging to `X`, satisfying each scalar inequality constraint, and solving the affine equality
-- constraint.
/-  A point lies in the perturbation feasible set exactly when it belongs to `X`, satisfies every
inequality constraint, and meets the affine equality constraint. -/

example : @recovered_0 = @_root_.value_function_feasible_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) (x : E) :
    x ∈ value_function_feasible_set X g A b u t ↔
      x ∈ X ∧ (∀ i : Fin m, g i x ≤ (u i : EReal)) ∧ A x + b = t := by
  first
  | exact _root_.mem_value_function_feasible_set
  | exact _root_.mem_value_function_feasible_set (X := X) (g := g) (A := A) (b := b) (u := u) (t := t) (x := x)
  | solve | apply _root_.mem_value_function_feasible_set <;> assumption

#print axioms recovered_1

def recovered_2 (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace) :
    perturbationSpace → EReal :=
  Function.uncurry fun u t ↦ sInf (f '' value_function_feasible_set X g A b u t)

-- Proof sketch: unfold `value_function`; evaluation at `(u, t)` is definitionally the infimum of
-- the image of `f` on `value_function_feasible_set X g A b u t`.
/-  Evaluating the perturbation value function at `(u, t)` gives the infimum of `f` over the
corresponding feasible set. -/

example : @recovered_2 = @_root_.value_function := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) :
    value_function X f g A b (u, t) =
      sInf (f '' value_function_feasible_set X g A b u t) := by
  first
  | exact _root_.value_function_apply
  | exact _root_.value_function_apply (X := X) (f := f) (g := g) (A := A) (b := b) (u := u) (t := t)
  | solve | apply _root_.value_function_apply <;> assumption

#print axioms recovered_3

theorem recovered_4 (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    {u w : inequalitySpace} {t : equalitySpace} (huw : ∀ i : Fin m, u i ≤ w i) :
    value_function_feasible_set X g A b u t ⊆ value_function_feasible_set X g A b w t := by
  first
  | exact _root_.value_function_feasible_set_mono_u
  | exact _root_.value_function_feasible_set_mono_u (X := X) (g := g) (A := A) (b := b) (u := u) (w := w) (t := t) (huw := huw)
  | solve | apply _root_.value_function_feasible_set_mono_u <;> assumption

#print axioms recovered_4

theorem recovered_5 (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    {u w : inequalitySpace} {t : equalitySpace} (huw : ∀ i : Fin m, u i ≤ w i) :
    value_function X f g A b (u, t) ≥ value_function X f g A b (w, t) := by
  first
  | exact _root_.value_function_antitone_u
  | exact _root_.value_function_antitone_u (X := X) (f := f) (g := g) (A := A) (b := b) (u := u) (w := w) (t := t) (huw := huw)
  | solve | apply _root_.value_function_antitone_u <;> assumption

#print axioms recovered_5

theorem recovered_6
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    {u : inequalitySpace} {t : equalitySpace}
    (huvt : (u, t) ∈ effective_domain (value_function X f g A b)) :
    X.Nonempty := by
  first
  | exact _root_.nonempty_of_mem_effective_domain_value_function
  | exact _root_.nonempty_of_mem_effective_domain_value_function (X := X) (f := f) (g := g) (A := A) (b := b) (u := u) (t := t) (huvt := huvt)
  | solve | apply _root_.nonempty_of_mem_effective_domain_value_function <;> assumption

#print axioms recovered_6

theorem recovered_7
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (hv_proper : IsProperExtendedRealFunction (value_function X f g A b)) :
    X.Nonempty := by
  first
  | exact _root_.value_function_nonempty_of_proper
  | exact _root_.value_function_nonempty_of_proper (X := X) (f := f) (g := g) (A := A) (b := b) (hv_proper := hv_proper)
  | solve | apply _root_.value_function_nonempty_of_proper <;> assumption

#print axioms recovered_7

local instance recovered_8
    (X : Set E) (g : Fin m → E → EReal) (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) :
    DecidablePred (fun x : E ↦ x ∈ value_function_feasible_set X g A b u t) :=
  Classical.decPred _

/-  Helper for Lemma 3.4: the joint feasible-if objective equals `f x` on feasible perturbation
triples `((u, t), x)` and `⊤` outside the perturbation feasible set. -/

example : @recovered_8 = @_root_.valueFunctionFeasibleSetMemDecidable := rfl
#print axioms recovered_8

def recovered_9 (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace) :
    perturbationSpace × E → EReal :=
  fun z ↦
    if z.2 ∈ value_function_feasible_set X g A b z.1.1 z.1.2 then
      f z.2
    else
      ⊤

-- Proof sketch: split on feasibility. On the feasible branch the joint objective is `f x`, while
-- on the infeasible branch the epigraph inequality is impossible because `⊤ ≤ (r : EReal)` fails.
/-  Helper for Lemma 3.4: the real-epigraph condition for `jointFeasibleObjective` is exactly
feasibility together with the epigraph condition for `f`. -/

example : @recovered_9 = @_root_.jointFeasibleObjective := rfl
#print axioms recovered_9

theorem recovered_10
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) (x : E) (r : ℝ) :
    jointFeasibleObjective X f g A b ((u, t), x) ≤ (r : EReal) ↔
      x ∈ value_function_feasible_set X g A b u t ∧ f x ≤ (r : EReal) := by
  first
  | exact _root_.mem_jointFeasibleObjective_epigraph_iff
  | exact _root_.mem_jointFeasibleObjective_epigraph_iff (X := X) (f := f) (g := g) (A := A) (b := b) (u := u) (t := t) (x := x) (r := r)
  | solve | apply _root_.mem_jointFeasibleObjective_epigraph_iff <;> assumption

#print axioms recovered_10

theorem recovered_11
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    {α β : ℝ} (hαβ : α + β = 1)
    {x₁ x₂ : E} {t₁ t₂ : equalitySpace}
    (hx₁ : A x₁ + b = t₁) (hx₂ : A x₂ + b = t₂) :
    A (α • x₁ + β • x₂) + b = α • t₁ + β • t₂ := by
  first
  | exact _root_.affineConstraint_combo_eq
  | exact _root_.affineConstraint_combo_eq (A := A) (b := b) (α := α) (β := β) (hαβ := hαβ) (x₁ := x₁) (x₂ := x₂) (t₁ := t₁) (t₂ := t₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.affineConstraint_combo_eq <;> assumption

#print axioms recovered_11

theorem recovered_12
    (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {u₁ u₂ : inequalitySpace} {t₁ t₂ : equalitySpace} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ value_function_feasible_set X g A b u₁ t₁)
    (hx₂ : x₂ ∈ value_function_feasible_set X g A b u₂ t₂) :
    α • x₁ + β • x₂ ∈
      value_function_feasible_set X g A b (α • u₁ + β • u₂) (α • t₁ + β • t₂) := by
  first
  | exact _root_.combo_mem_valueFunctionFeasibleSet
  | exact _root_.combo_mem_valueFunctionFeasibleSet (X := X) (g := g) (A := A) (b := b) (hg_convex := hg_convex) (hX_convex := hX_convex) (α := α) (β := β) (hα := hα) (hβ := hβ) (hαβ := hαβ) (u₁ := u₁) (u₂ := u₂) (t₁ := t₁) (t₂ := t₂) (x₁ := x₁) (x₂ := x₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.combo_mem_valueFunctionFeasibleSet <;> assumption

#print axioms recovered_12

theorem recovered_13
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X) :
    is_convex_function (jointFeasibleObjective X f g A b) := by
  first
  | exact _root_.jointFeasibleObjective_isConvex
  | exact _root_.jointFeasibleObjective_isConvex (X := X) (f := f) (g := g) (A := A) (b := b) (hf_convex := hf_convex) (hg_convex := hg_convex) (hX_convex := hX_convex)
  | solve | apply _root_.jointFeasibleObjective_isConvex <;> assumption

#print axioms recovered_13

@[simp] theorem recovered_14
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (u : inequalitySpace) (t : equalitySpace) :
    value_function X f g A b (u, t) =
      sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b ((u, t), x)) := by
  first
  | exact _root_.valueFunction_eq_partialInf_jointFeasibleObjective
  | exact _root_.valueFunction_eq_partialInf_jointFeasibleObjective (X := X) (f := f) (g := g) (A := A) (b := b) (u := u) (t := t)
  | solve | apply _root_.valueFunction_eq_partialInf_jointFeasibleObjective <;> assumption

#print axioms recovered_14

theorem recovered_15 (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] equalitySpace) (b : equalitySpace)
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X) :
    is_convex_function (value_function X f g A b) := by
  first
  | exact _root_.value_function_is_convex
  | exact _root_.value_function_is_convex (X := X) (f := f) (g := g) (A := A) (b := b) (hf_convex := hf_convex) (hg_convex := hg_convex) (hX_convex := hX_convex)
  | solve | apply _root_.value_function_is_convex <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_67440b9c78d78b91799e45c3
