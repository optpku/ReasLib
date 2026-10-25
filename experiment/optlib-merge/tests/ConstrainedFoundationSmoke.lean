import «experiment».«optlib-merge».tests.ConstrainedFoundationRecovery

noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem

-- All constraints, including values outside the active finite index sets, survive.
def emptyProblem : Constrained_OptimizationProblem ℝ ∅ ∅ :=
  ⟨univ, fun i x => i + x, fun i x => i - x, by simp, fun x => -(x ^ 2)⟩

example (i : ℕ) (x : ℝ) : emptyProblem.equality_constraints i x = i + x := rfl
example (i : ℕ) (x : ℝ) : emptyProblem.inequality_constraints i x = i - x := rfl
example (x : ℝ) : emptyProblem.FeasPoint x := by simp [FeasPoint, emptyProblem]

-- The original strict-local-minimum name has a reversed inequality. Preserve it
-- and demonstrate the actual strict maximum, rather than silently repairing it.
example : emptyProblem.Strict_Local_Minimum 0 := by
  refine ⟨by simp [FeasPoint, emptyProblem], 1, zero_lt_one, ?_⟩
  intro y _ _ hy
  have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  change -(0 ^ 2 : ℝ) > -(y ^ 2)
  linarith

example : Convex ℝ (emptyProblem.linearized_feasible_directions 0) :=
  linearized_feasible_directions_convex 0

-- The source affine predicate includes a constant offset and needs no completeness.
example : IsLinear (fun x : ℝ => x + 3) := by
  exact ⟨1, 3, by ext x; simp⟩

-- Nonempty active constraints: one active inequality permits positive directions,
-- while a second inactive inequality has the opposite gradient and must be ignored.
def rayProblem : Constrained_OptimizationProblem ℝ ∅ {1, 2} :=
  ⟨univ, fun _ _ => 0, fun i x => if i = 1 then x else 1 - x,
    by simp, fun x => x⟩
example : rayProblem.active_set 0 = {1} := by
  ext i
  simp [active_set, rayProblem]
  omega
example : (1 : ℝ) ∈ rayProblem.linearized_feasible_directions 0 := by
  simp [linearized_feasible_directions, active_set, rayProblem, gradient_eq_deriv']

section FeasibleBridge
variable {E : Type*} {τ σ : Finset ℕ}
variable (p : Constrained_OptimizationProblem E τ σ)

-- Equality constraints stay in the ambient domain; inequalities change sign.
-- The explicit equivalence permits every enumeration, including empty sets.
theorem feasSet_eq_canonical (e : σ ≃ Fin (Fintype.card σ)) :
    p.FeasSet = dual_projected_subgradient_feasible_set
      {x | x ∈ p.domain ∧ ∀ i ∈ τ, p.equality_constraints i x = 0}
      (fun i x => -p.inequality_constraints (e.symm i) x) := by
  ext x
  change (x ∈ p.domain ∧ (∀ i ∈ τ, p.equality_constraints i x = 0) ∧
    ∀ j ∈ σ, 0 ≤ p.inequality_constraints j x) ↔
    (x ∈ p.domain ∧ ∀ i ∈ τ, p.equality_constraints i x = 0) ∧
    ∀ i : Fin (Fintype.card σ), -p.inequality_constraints (e.symm i) x ≤ 0
  constructor
  · rintro ⟨hx, he, hi⟩
    exact ⟨⟨hx, he⟩, fun i => neg_nonpos.mpr (hi _ (e.symm i).property)⟩
  · rintro ⟨⟨hx, he⟩, hi⟩
    refine ⟨hx, he, fun j hj => ?_⟩
    simpa using neg_nonpos.mp (hi (e ⟨j, hj⟩))

example (x : E) :
    p.Global_Minimum x ↔ p.FeasPoint x ∧ IsMinOn p.objective p.FeasSet x := Iff.rfl
example (x : E) :
    p.Global_Maximum x ↔ p.FeasPoint x ∧ IsMaxOn p.objective p.FeasSet x := Iff.rfl

-- The two finite multiplier families are concatenated, with a sign change on
-- both constraint families; multiplier values need no positivity assumption.
theorem lagrange_eq_canonical (e : (τ ⊕ σ) ≃ Fin (Fintype.card (τ ⊕ σ)))
    (x : E) (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) :
    p.Lagrange_function x lambda1 lambda2 =
      lagrangian p.objective
        (fun y => WithLp.toLp 2 (fun i =>
          -Sum.elim (fun j : τ => p.equality_constraints j y)
            (fun j : σ => p.inequality_constraints j y) (e.symm i)))
        (WithLp.toLp 2 (fun i => Sum.elim lambda1 lambda2 (e.symm i))) x := by
  classical
  rw [lagrangian_apply]
  change p.objective x - (∑ i, lambda1 i * p.equality_constraints i x) -
    (∑ j, lambda2 j * p.inequality_constraints j x) =
    p.objective x + ∑ i, Sum.elim lambda1 lambda2 (e.symm i) *
      (-Sum.elim (fun j : τ => p.equality_constraints j x)
        (fun j : σ => p.inequality_constraints j x) (e.symm i))
  have hsum := e.symm.sum_comp (fun z : τ ⊕ σ =>
    Sum.elim lambda1 lambda2 z *
      (-Sum.elim (fun j : τ => p.equality_constraints j x)
        (fun j : σ => p.inequality_constraints j x) z))
  rw [hsum]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
  ring
end FeasibleBridge
end OptlibRecovery.Constrained
