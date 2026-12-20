/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LagrangianRelaxation

/-!
# Surrogate relaxation and dual bounds

A surrogate relaxation replaces a system of inequalities by a single
weighted inequality while retaining the base feasible set. With nonnegative
weights, every feasible point of the original maximization problem satisfies
the weighted inequality, so the supremum over the relaxed set bounds the
original value from above.

The surrogate dual takes the infimum of these bounds over nonnegative
weights. Its value lies between the original optimum and the Lagrangian
dual value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 8.5.
-/

open scoped Matrix

@[expose] public section

namespace SurrogateRelaxation

variable {m₁ n : ℕ}

/-- The surrogate-feasible set `{x ∈ Q | λ A₁ x ≤ λ b¹}` attached to the multiplier vector `λ`. -/
def feasibleSet
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ Q ∧ lam ⬝ᵥ (A₁ *ᵥ x) ≤ lam ⬝ᵥ b₁}

/-- Membership in `feasibleSet A₁ b₁ Q λ` means exactly that `x ∈ Q` and the
scalarized inequality `λ A₁ x ≤ λ b¹` holds. -/
theorem mem_feasibleSet_iff
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ}
    {b₁ : Fin m₁ → ℝ}
    {Q : Set (Fin n → ℝ)}
    {lam : Fin m₁ → ℝ}
    {x : Fin n → ℝ} :
    x ∈ feasibleSet A₁ b₁ Q lam ↔
      x ∈ Q ∧ lam ⬝ᵥ (A₁ *ᵥ x) ≤ lam ⬝ᵥ b₁ :=
  Iff.rfl

/-- Every point in the base set `Q` satisfying `A₁ x ≤ b¹` coordinatewise also satisfies
the surrogate inequality for any nonnegative multiplier vector `λ`. -/
theorem integerFeasibleSet_subset_feasibleSet
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam) :
    lagrangian_integer_feasible_set A₁ b₁ Q ⊆ feasibleSet A₁ b₁ Q lam := by
  intro x hx
  rw [mem_lagrangian_integer_feasible_set_iff] at hx
  refine ⟨hx.1, ?_⟩
  have hslack : 0 ≤ b₁ - A₁ *ᵥ x := fun i ↦ sub_nonneg.mpr (hx.2 i)
  have hdot : 0 ≤ lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := dotProduct_nonneg_of_nonneg hlam hslack
  rw [dotProduct_sub] at hdot
  exact le_of_sub_nonneg hdot

/-- The surrogate relaxation value `z_SD(λ)` is the extended-real supremum of the objective
`c x` over the points `x ∈ Q` satisfying the scalarized inequality `λ A₁ x ≤ λ b¹`. -/
noncomputable def relaxationValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) : EReal :=
  sSup ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' feasibleSet A₁ b₁ Q lam)

/-- `relaxationValue A₁ b₁ c Q λ` unfolds to the supremum of `c x` over
`feasibleSet A₁ b₁ Q λ`. -/
theorem relaxationValue_eq_sSup
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) :
    relaxationValue A₁ b₁ c Q lam =
      sSup
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          feasibleSet A₁ b₁ Q lam) :=
  rfl

/-- A surrogate-feasible point has nonnegative Lagrangian penalty `λ (b¹ - A₁ x)`. Equivalently,
its original objective value is bounded above by the penalized Lagrangian objective. -/
theorem objective_le_lagrangianObjective
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ feasibleSet A₁ b₁ Q lam) :
    c ⬝ᵥ x ≤ c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
  have hpenalty : 0 ≤ lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
    rw [dotProduct_sub]
    exact sub_nonneg.mpr hx.2
  exact le_add_of_nonneg_right hpenalty

/-- For every multiplier vector `λ`, the surrogate relaxation value is at most the
Lagrangian relaxation value over `convexHull ℝ Q`. -/
theorem relaxationValue_le_lagrangianValue_convexHull
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) :
    relaxationValue A₁ b₁ c Q lam ≤
      lagrangian_relaxation_value A₁ b₁ c (convexHull ℝ Q) lam := by
  -- Expand the surrogate relaxation value as a supremum over surrogate-feasible witnesses.
  rw [relaxationValue_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  have hobjective :
      ((c ⬝ᵥ x : ℝ) : EReal) ≤
        ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal) := by
    -- A surrogate-feasible point has nonnegative penalty, so the penalized objective dominates.
    exact_mod_cast
      (objective_le_lagrangianObjective A₁ b₁ c Q lam hx)
  -- Insert the same point into the Lagrangian supremum over the convex hull of `Q`.
  exact hobjective.trans <|
    lagrangian_objective_le_lagrangian_relaxation_value A₁ b₁ c (convexHull ℝ Q) lam
      (subset_convexHull ℝ Q hx.1)

/-- The surrogate dual value `z_SD := inf_{λ ≥ 0} z_SD(λ)`. -/
noncomputable def dualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) : EReal :=
  sInf
    ((fun lam : Fin m₁ → ℝ ↦ relaxationValue A₁ b₁ c Q lam) ''
      Set.Ici (0 : Fin m₁ → ℝ))

/-- `dualValue A₁ b₁ c Q` unfolds to the infimum of `z_SD(λ)` over the nonnegative
multiplier vectors. -/
theorem dualValue_eq_sInf
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    dualValue A₁ b₁ c Q =
      sInf
        ((fun lam : Fin m₁ → ℝ ↦ relaxationValue A₁ b₁ c Q lam) ''
          Set.Ici (0 : Fin m₁ → ℝ)) :=
  rfl

/-- Every nonnegative multiplier vector yields a surrogate relaxation value that bounds
the integer-program value from above. -/
theorem integerProgramValue_le_relaxationValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam) :
    integer_program_value A₁ b₁ c Q ≤ relaxationValue A₁ b₁ c Q lam := by
  -- Expand both values as suprema of objective values over their feasible sets.
  rw [integer_program_value_eq_sSup, relaxationValue_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  -- A feasible integer-program point is surrogate-feasible for every `λ ≥ 0`.
  exact le_sSup ⟨x,
    integerFeasibleSet_subset_feasibleSet A₁ b₁ Q lam hlam hx, rfl⟩

/-- The integer-program value is at most the surrogate dual value, the infimum of the
surrogate relaxation values over the nonnegative multipliers. -/
theorem integerProgramValue_le_dualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    integer_program_value A₁ b₁ c Q ≤ dualValue A₁ b₁ c Q := by
  -- Bound `z_I` by every fixed-`λ` surrogate relaxation and then infimize over `λ ≥ 0`.
  rw [dualValue_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact integerProgramValue_le_relaxationValue A₁ b₁ c Q lam hlam

/-- The surrogate dual value is at most the Lagrangian dual value for the same
constraints, objective, and base set `Q`. -/
theorem dualValue_le_lagrangianDualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    dualValue A₁ b₁ c Q ≤ LagrangianRelaxation.dualValue A₁ b₁ c Q := by
  -- Compare the two dual infima pointwise at each nonnegative multiplier vector.
  rw [dualValue_eq_sInf, LagrangianRelaxation.dualValue_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  -- The surrogate dual infimum is below the chosen surrogate value, which is below the
  -- corresponding Lagrangian relaxation value on `Q`.
  have hsurrogate :
      sInf
          ((fun lam : Fin m₁ → ℝ ↦ relaxationValue A₁ b₁ c Q lam) ''
            Set.Ici (0 : Fin m₁ → ℝ)) ≤
        relaxationValue A₁ b₁ c Q lam := by
    exact sInf_le ⟨lam, hlam, rfl⟩
  exact hsurrogate.trans <|
    (relaxationValue_le_lagrangianValue_convexHull A₁ b₁ c Q lam).trans <|
      by
        rw [← LagrangianRelaxation.relaxationValue_eq_convexHull A₁ b₁ c Q lam]

end SurrogateRelaxation
