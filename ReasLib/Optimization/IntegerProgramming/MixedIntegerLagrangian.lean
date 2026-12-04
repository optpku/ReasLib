/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.Embedding
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.LagrangianRelaxation
public import ReasLib.Optimization.LinearProgramming.StandardForm

/-!
# Lagrangian relaxations for mixed-integer maximization

Dualizing the equality block with unrestricted multipliers leaves the
inequalities, nonnegativity, and integrality of the designated leading
coordinates in the base set. For each multiplier, the extended-real
relaxation value bounds the original maximization value from above because
the equality penalty vanishes at feasible points.

For a split into two mixed-integer base sets, the module defines the
Lagrangian for the equality of the two copies, its dual value, and the
maximization value over the intersection of the separate convex hulls.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.5.
-/

public section

open scoped Matrix

variable {m₁ m₂ n p : ℕ}

namespace MixedIntegerLagrangian

/-- The index set of the first `p` coordinates of `Fin n`. -/
abbrev prefixIndices
    (hp : p ≤ n) : Finset (Fin n) :=
  Finset.univ.image (Fin.castLEEmb hp)

/-- Integrality on `prefixIndices hp` is exactly integrality of the first `p`
coordinates. -/
theorem integralOnPrefixIndices_iff
    (hp : p ≤ n)
    (x : Fin n → ℝ) :
    (∀ j ∈ prefixIndices hp, ∃ z : ℤ, x j = (z : ℝ)) ↔
      ∀ j : Fin p, ∃ z : ℤ, x (Fin.castLE hp j) = (z : ℝ) := by
  rw [prefixIndices, Finset.forall_mem_image]
  simp only [Finset.mem_univ, true_implies, Fin.coe_castLEEmb]

end MixedIntegerLagrangian

/-- The easy block `Q = {x ∈ ℝ^n_+ | A₂ x ≤ b², x₁, ..., x_p ∈ ℤ}` obtained by keeping the nice
constraints, the nonnegativity constraints, and the explicit integrality conditions on the first
`p` variables. -/
@[expose] def mixed_integer_equality_lagrangian_base_set
    (hp : p ≤ n)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ) : Set (Fin n → ℝ) :=
  mixed_integer_feasible_set A₂ b₂ (MixedIntegerLagrangian.prefixIndices hp) ∩
    {x : Fin n → ℝ | 0 ≤ x}

/-- Membership in `mixed_integer_equality_lagrangian_base_set hp A₂ b₂` is exactly the conjunction
of the constraints `A₂ x ≤ b²`, integrality of the first `p` coordinates, and nonnegativity
of all coordinates. -/
theorem mem_mixed_integer_equality_lagrangian_base_set_iff
    (hp : p ≤ n)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (x : Fin n → ℝ) :
    x ∈ mixed_integer_equality_lagrangian_base_set hp A₂ b₂ ↔
      A₂ *ᵥ x ≤ b₂ ∧ (∀ j : Fin p, ∃ z : ℤ, x (Fin.castLE hp j) = (z : ℝ)) ∧ 0 ≤ x := by
  constructor
  · rintro ⟨hx_mixed, hx_nonneg⟩
    rcases (mem_mixed_integer_feasible_set_iff A₂ b₂ (MixedIntegerLagrangian.prefixIndices hp) x).1 hx_mixed
      with ⟨hA₂, hInt⟩
    exact ⟨hA₂, (MixedIntegerLagrangian.integralOnPrefixIndices_iff hp x).1 hInt, hx_nonneg⟩
  · rintro ⟨hA₂, hInt, hx_nonneg⟩
    refine ⟨?_, hx_nonneg⟩
    exact (mem_mixed_integer_feasible_set_iff A₂ b₂ (MixedIntegerLagrangian.prefixIndices hp) x).2
      ⟨hA₂, (MixedIntegerLagrangian.integralOnPrefixIndices_iff hp x).2 hInt⟩

namespace MixedIntegerLagrangian

/-- The feasible set `{x ∈ ℝ^n_+ | A₁ x = b¹, A₂ x ≤ b², x₁, ..., x_p ∈ ℤ}`. -/
@[expose] def feasibleSet
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ) : Set (Fin n → ℝ) :=
  LinearProgramming.standardEqualityForm A₁ b₁ ∩
    mixed_integer_feasible_set A₂ b₂ (prefixIndices hp)

/-- Membership in `feasibleSet hp A₁ b₁ A₂ b₂` is exactly the conjunction
of the equality constraints `A₁ x = b¹`, the inequalities `A₂ x ≤ b²`, integrality of the
first `p` coordinates, and nonnegativity. -/
theorem mem_feasibleSet_iff
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (x : Fin n → ℝ) :
    x ∈ feasibleSet hp A₁ b₁ A₂ b₂ ↔
      A₁ *ᵥ x = b₁ ∧
        A₂ *ᵥ x ≤ b₂ ∧
          (∀ j : Fin p, ∃ z : ℤ, x (Fin.castLE hp j) = (z : ℝ)) ∧
            0 ≤ x := by
  constructor
  · rintro ⟨hx_eq, hx_mixed⟩
    rcases (LinearProgramming.mem_standardEqualityForm_iff).1 hx_eq with ⟨hEq, hx_nonneg⟩
    rcases (mem_mixed_integer_feasible_set_iff A₂ b₂ (prefixIndices hp) x).1 hx_mixed
      with ⟨hA₂, hInt⟩
    exact ⟨hEq, hA₂, (integralOnPrefixIndices_iff hp x).1 hInt, hx_nonneg⟩
  · rintro ⟨hEq, hA₂, hInt, hx_nonneg⟩
    refine ⟨?_, ?_⟩
    · exact (LinearProgramming.mem_standardEqualityForm_iff).2 ⟨hEq, hx_nonneg⟩
    · exact (mem_mixed_integer_feasible_set_iff A₂ b₂ (prefixIndices hp) x).2
        ⟨hA₂, (integralOnPrefixIndices_iff hp x).2 hInt⟩

/-- The extended-real integer-program value `z_I` uses `integer_program_value` on the
mixed-integer feasible set with zero additional inequality rows. -/
noncomputable abbrev integerValue
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ) : EReal :=
  integer_program_value (0 : Matrix (Fin 0) (Fin n) ℝ) (0 : Fin 0 → ℝ) c
    (feasibleSet hp A₁ b₁ A₂ b₂)

/-- The mixed-integer maximization value equals `integer_program_value` on its feasible set
with a zero-row matrix and right-hand side. -/
theorem integerValue_eq_integer_program_value
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ) :
    integerValue hp A₁ b₁ A₂ b₂ c =
      integer_program_value (0 : Matrix (Fin 0) (Fin n) ℝ) (0 : Fin 0 → ℝ) c
        (feasibleSet hp A₁ b₁ A₂ b₂) :=
  rfl

/-- `integerValue hp A₁ b₁ A₂ b₂ c` unfolds to the supremum of
the objective over `feasibleSet hp A₁ b₁ A₂ b₂`. -/
theorem integerValue_eq_sSup
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ) :
    integerValue hp A₁ b₁ A₂ b₂ c =
      sSup
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          feasibleSet hp A₁ b₁ A₂ b₂) := by
  rw [integerValue_eq_integer_program_value, integer_program_value_eq_sSup]
  have hFeasible :
      lagrangian_integer_feasible_set (0 : Matrix (Fin 0) (Fin n) ℝ) (0 : Fin 0 → ℝ)
          (feasibleSet hp A₁ b₁ A₂ b₂) = feasibleSet hp A₁ b₁ A₂ b₂ := by
    ext x
    rw [mem_lagrangian_integer_feasible_set_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, fun i ↦ Fin.elim0 i⟩⟩
  rw [hFeasible]

/-- The Lagrangian relaxation obtained by dualizing the complicating equalities `A₁ x = b¹` while
keeping the mixed-integer set `Q`: it maximizes
`c x + λ (b¹ - A₁ x)` over `Q`, with unrestricted multiplier vector `λ`. -/
noncomputable abbrev relaxationValue
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ) : EReal :=
  lagrangian_relaxation_value A₁ b₁ c (mixed_integer_equality_lagrangian_base_set hp A₂ b₂) lam

/-- The equality-relaxation value equals `lagrangian_relaxation_value` on the mixed-integer
base set at the given multiplier. -/
theorem relaxationValue_eq_lagrangian_relaxation_value
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ) :
    relaxationValue hp A₁ b₁ A₂ b₂ c lam =
      lagrangian_relaxation_value A₁ b₁ c
        (mixed_integer_equality_lagrangian_base_set hp A₂ b₂) lam :=
  rfl

/-- `relaxationValue hp A₁ b₁ A₂ b₂ c λ` unfolds to the
supremum of the equality-penalized objective over
`mixed_integer_equality_lagrangian_base_set hp A₂ b₂`. -/
theorem relaxationValue_eq_sSup
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ) :
    relaxationValue hp A₁ b₁ A₂ b₂ c lam =
      sSup
        ((fun x : Fin n → ℝ ↦
            ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal)) ''
          mixed_integer_equality_lagrangian_base_set hp A₂ b₂) :=
  lagrangian_relaxation_value_eq_sSup A₁ b₁ c
    (mixed_integer_equality_lagrangian_base_set hp A₂ b₂) lam

/-- Every feasible point of the equality-constrained mixed-integer
problem belongs to the Lagrangian base set obtained by dropping the complicating equalities. -/
private lemma feasibleSet_subset_baseSet
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ) :
    feasibleSet hp A₁ b₁ A₂ b₂ ⊆
      mixed_integer_equality_lagrangian_base_set hp A₂ b₂ := by
  intro x hx
  -- Forget the equality block and keep the nice constraints, integrality, and nonnegativity.
  rcases (mem_feasibleSet_iff hp A₁ b₁ A₂ b₂ x).1 hx with
    ⟨-, hA₂, hInt, hx_nonneg⟩
  exact (mem_mixed_integer_equality_lagrangian_base_set_iff hp A₂ b₂ x).2
    ⟨hA₂, hInt, hx_nonneg⟩

/-- On the original feasible set, the equality slack `b₁ - A₁ *ᵥ x`
vanishes coordinatewise. -/
private lemma slack_eq_zero_of_mem_feasible
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ feasibleSet hp A₁ b₁ A₂ b₂) :
    b₁ - A₁ *ᵥ x = 0 := by
  -- Extract the exact equality block and rewrite the slack function one coordinate at a time.
  rcases (mem_feasibleSet_iff hp A₁ b₁ A₂ b₂ x).1 hx with
    ⟨hEq, -, -, -⟩
  ext i
  have hEqi : (A₁ *ᵥ x) i = b₁ i :=
    congrArg (fun y => y i) hEq
  simpa using sub_eq_zero.mpr hEqi.symm

/-- Each original feasible point contributes an objective value bounded
above by the equality-constraint Lagrangian relaxation value. -/
private lemma objective_le_relaxationValue_of_mem_feasible
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ feasibleSet hp A₁ b₁ A₂ b₂) :
    ((c ⬝ᵥ x : ℝ) : EReal) ≤
      relaxationValue hp A₁ b₁ A₂ b₂ c lam :=
  LagrangianRelaxation.objective_le_relaxationValue_of_slack_eq_zero A₁ b₁ c
    (mixed_integer_equality_lagrangian_base_set hp A₂ b₂) lam
    (feasibleSet_subset_baseSet hp A₁ b₁ A₂ b₂ hx)
    (slack_eq_zero_of_mem_feasible hp A₁ b₁ A₂ b₂ hx)

/-- For every real multiplier vector, the equality-constraint Lagrangian relaxation over
`{x ∈ ℝ^n_+ | A₂ x ≤ b², x₁, ..., x_p ∈ ℤ}` bounds the mixed-integer maximization value
from above because the penalty vanishes at every feasible point. -/
theorem integerValue_le_relaxationValue
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ) :
    integerValue hp A₁ b₁ A₂ b₂ c ≤
      relaxationValue hp A₁ b₁ A₂ b₂ c lam := by
  -- Rewrite the primal value as the supremum over feasible-point objective values.
  rw [integerValue_eq_sSup]
  -- Bound each feasible witness by the pointwise Lagrangian estimate with zero equality slack.
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact
    objective_le_relaxationValue_of_mem_feasible
      hp A₁ b₁ A₂ b₂ c lam hx

/-- The equality-constraint Lagrangian relaxation value is at least the mixed-integer
maximization value for every real multiplier vector. -/
theorem relaxationValue_ge_integerValue
    (hp : p ≤ n)
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ) :
    relaxationValue hp A₁ b₁ A₂ b₂ c lam ≥
      integerValue hp A₁ b₁ A₂ b₂ c :=
  integerValue_le_relaxationValue
    hp A₁ b₁ A₂ b₂ c lam

end MixedIntegerLagrangian
