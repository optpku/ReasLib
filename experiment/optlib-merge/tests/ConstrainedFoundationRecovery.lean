/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Shengyang Xu, Yuxuan Wu
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Convex.Cone.Dual
import ReasLib.Optimization.Constraints.FeasibleSet
import ReasLib.Optimization.Duality.Lagrangian
open InnerProductSpace Set BigOperators
set_option linter.unusedVariables false

noncomputable section

namespace OptlibRecovery.Constrained

variable {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {τ σ : Finset ℕ}

/-
  the definition of an unconstrained optimization problem.
  The objective function is a function from a Hilbert space to ℝ.
  The equality constraints are a set of functions from a Hilbert space to ℝ.
  The inequality constraints are a set of functions from a Hilbert space to ℝ.
-/
structure Constrained_OptimizationProblem (E : Type _) (τ σ : Finset ℕ) where
  (domain : Set E)
  (equality_constraints : (i : ℕ) → E → ℝ)
  (inequality_constraints : (j : ℕ) → E → ℝ)
  (eq_ine_not_intersect : τ ∩ σ = ∅)
  (objective : E → ℝ)

namespace Constrained_OptimizationProblem

variable {p : Constrained_OptimizationProblem E τ σ} {x : E}

open Topology InnerProductSpace Set Filter Tendsto

/-
  The feasible point is a point that satisfies all the constraints.
-/
def FeasPoint (point : E) : Prop :=
  point ∈ p.domain ∧ (∀ i ∈ τ, p.equality_constraints i point = 0)
  ∧ (∀ j ∈ σ, p.inequality_constraints j point ≥ 0)

/-
  The feasible set is the set that satisfies all the constraints. Denote the set as Ω
-/
def FeasSet : Set E :=
  {point | p.FeasPoint point}

/-
  A point x₁ ∈ Ω is a global minimizer if f x₁ ≤ f x for all x ∈ Ω.
-/
def Global_Minimum (point : E) : Prop :=
  (p.FeasPoint point) ∧ IsMinOn p.objective p.FeasSet point

/-
  A point x₁ ∈ Ω is a global maximizer if f x₁ ≥ f x for all x ∈ Ω.
-/
def Global_Maximum (point : E) : Prop :=
  (p.FeasPoint point) ∧ IsMaxOn p.objective p.FeasSet point

/-
  A point x₁ ∈ Ω is a local minimizer if there is a neighborhood B of x₁
  such that f x₁ ≤ f x for all x ∈ B ∩ Ω.
-/
def Local_Minimum (point : E) : Prop :=
  (p.FeasPoint point) ∧ IsLocalMinOn p.objective p.FeasSet point

/-
  A point x₁ ∈ Ω is a local maximizer if there is a neighborhood B of x₁
  such that f x₁ ≥ f x for all x ∈ B ∩ Ω.
-/
def Local_Maximum (point : E) : Prop :=
  (p.FeasPoint point) ∧ IsLocalMaxOn p.objective p.FeasSet point

/-
  A vector x∗ is a strict local solution (also called a strong local solution) if x∗ ∈ Ω and there
  is a neighborhood B of x∗ such that f (x) > f (x∗) for all x ∈ B ∩ Ω with x ≠ x∗.
-/
def Strict_Local_Minimum (point : E) : Prop :=
  (p.FeasPoint point) ∧ (∃ ε > 0, ∀ y, p.FeasPoint y → y ∈ Metric.ball point ε → y ≠ point
  → p.objective point > p.objective y)

/-
  The active set A(x) at any feasible x consists of the equality constraint indices from E
  together with the indices of the inequality constraints i for which c_i(x) = 0;
-/
def active_set (point : E) : Finset ℕ :=
  τ ∪ σ.filter fun i : ℕ ↦ p.inequality_constraints i point = (0 : ℝ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma equality_constraint_active_set (point : E) : τ ⊆ p.active_set point :=
  fun i itau ↦ Finset.mem_union_left _ itau
/-
  Given a feasible point x and the active constraint set A(x) of Definition 12.1, the set of
  linearized feasible directions is defined as
-/
def linearized_feasible_directions (point : E) : Set E :=
  {v | (∀ i ∈ τ, ⟪gradient (p.equality_constraints i) point, v⟫_ℝ = (0 : ℝ))
    ∧ ∀ j ∈ σ ∩ (p.active_set point), ⟪gradient (p.inequality_constraints j) point, v⟫_ℝ ≥ (0 : ℝ)}

/-
  Given the point x and the active set A(x), we say that the linear
  independence constraint qualification (LICQ) holds if the set of active constraint gradients
  {∇ci(x), i ∈ A(x)} is linearly independent.
-/
def LICQ (point : E) : Prop :=
  LinearIndependent ℝ (fun i : p.active_set point ↦
    if i.1 ∈ τ then gradient (p.equality_constraints i.1) point else gradient (p.inequality_constraints i.1) point)

/-
  Lagrangian function for the general problem
-/
def Lagrange_function :=
  fun (x : E) (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) ↦ (p.objective x)
    - (Finset.sum Finset.univ fun i ↦ (lambda1 i) * p.equality_constraints i x)
    - (Finset.sum Finset.univ fun j ↦ (lambda2 j) * p.inequality_constraints j x)

section linear

variable {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsLinear (f : E → ℝ) : Prop := ∃ a, ∃ b, f = fun x ↦ (inner ℝ x a : ℝ) + b

lemma IsLinear_iff (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner ℝ x a : ℝ) + b := by rfl

lemma IsLinear_iff' (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner ℝ a x : ℝ) + b := by
  constructor
  repeat rintro ⟨a, b, rfl⟩; exact ⟨a, b, by ext x; simp; exact real_inner_comm _ _⟩

end linear

/-
  Linear Constraint Qualification
-/
def LinearCQ (point : E) : Prop :=
  (∀ i ∈ (p.active_set point ∩ τ), IsLinear (p.equality_constraints i)) ∧
  ∀ i ∈ (p.active_set point ∩ σ), IsLinear (p.inequality_constraints i)

end Constrained_OptimizationProblem

end OptlibRecovery.Constrained

end


namespace OptlibRecovery.Constrained
noncomputable section
open Set InnerProductSpace
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {τ σ : Finset ℕ} {p : Constrained_OptimizationProblem E τ σ}
-- OPTLIB-0747. The two signs of every equality gradient encode equality,
-- while active inequality gradients encode the original nonnegative direction.
theorem linearized_feasible_directions_convex (point : E) :
    Convex ℝ (p.linearized_feasible_directions point) := by
  let A : Set E := Set.range (fun i : τ => gradient (p.equality_constraints i) point)
  let B : Set E := Set.range (fun j : (σ ∩ p.active_set point : Finset ℕ) =>
    gradient (p.inequality_constraints j) point)
  let S : Set E := (A ∪ -A) ∪ B
  have heq : p.linearized_feasible_directions point =
      (PointedCone.dual (innerₗ E) S : Set E) := by
    ext v
    change ((∀ i ∈ τ, ⟪gradient (p.equality_constraints i) point, v⟫_ℝ = 0) ∧
      ∀ j ∈ σ ∩ p.active_set point, 0 ≤ ⟪gradient (p.inequality_constraints j) point, v⟫_ℝ) ↔ _
    change _ ↔ (∀ ⦃z : E⦄, z ∈ S → 0 ≤ ⟪z, v⟫_ℝ)
    constructor
    · rintro ⟨he, hi⟩ z (hz | hz)
      · rcases hz with hz | hz
        · obtain ⟨i, rfl⟩ := hz
          simp only [he i i.property, le_refl]
        · have hz' : -z ∈ A := hz
          obtain ⟨i, heqz⟩ := hz'
          have hzval : z = -gradient (p.equality_constraints i) point := by
            simpa only [neg_neg] using (congrArg Neg.neg heqz).symm
          rw [hzval]
          simp only [inner_neg_left, he i i.property, neg_zero, le_refl]
      · obtain ⟨j, rfl⟩ := hz
        exact hi j j.property
    · intro hv
      constructor
      · intro i hi
        have hpos := hv (show gradient (p.equality_constraints i) point ∈ S from
          Or.inl (Or.inl ⟨⟨i, hi⟩, rfl⟩))
        have hneg := hv (show -gradient (p.equality_constraints i) point ∈ S from
          Or.inl (Or.inr (by
            change -(-gradient (p.equality_constraints i) point) ∈ A
            simpa only [neg_neg] using (show gradient (p.equality_constraints i) point ∈ A from ⟨⟨i, hi⟩, rfl⟩))))
        simp only [inner_neg_left] at hpos hneg
        exact le_antisymm (by linarith) hpos
      · intro j hj
        exact hv (show gradient (p.inequality_constraints j) point ∈ S from Or.inr ⟨⟨j, hj⟩, rfl⟩)
  rw [heq]
  exact (PointedCone.dual (innerₗ E) S).convex
end
end OptlibRecovery.Constrained
