/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.Subgradient
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Lagrangian relaxation for integer maximization

Relaxing the inequalities `A₁ x ≤ b₁` adds the multiplier-weighted slack to the
linear objective and maximizes over the base set `Q`. Nonnegative multipliers
give upper bounds on the original optimum, which can be used to fathom
branch-and-bound nodes. An optimizer of the relaxed problem supplies a
subgradient through its slack. The relaxation value is unchanged on the
convex hull of `Q`, and the infimum over nonnegative multipliers bounds
the optimum of the convexified problem.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 8.
-/

open scoped Matrix

@[expose] public section

section Proposition81

variable {m₁ n : ℕ}



/-- The feasible set of the integer program obtained by intersecting the base set `Q` with the
complicating inequalities `A₁ x ≤ b¹`. -/
def lagrangian_integer_feasible_set
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ Q ∧ A₁ *ᵥ x ≤ b₁}

/-- `lagrangian_integer_feasible_set A₁ b₁ Q` means exactly that `x ∈ Q` and `A₁ x ≤ b¹`
coordinatewise. -/
theorem mem_lagrangian_integer_feasible_set_iff
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ}
    {b₁ : Fin m₁ → ℝ}
    {Q : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ lagrangian_integer_feasible_set A₁ b₁ Q ↔
      x ∈ Q ∧ A₁ *ᵥ x ≤ b₁ :=
  Iff.rfl

/-- The value `z_I` of the integer program
`max { c x | x ∈ Q, A₁ x ≤ b¹ }`, represented in `EReal` so that infeasible instances have
value `⊥ = -∞` and unbounded-above instances have value `⊤ = +∞`. -/
noncomputable def integer_program_value
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) : EReal :=
  sSup
    ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
      lagrangian_integer_feasible_set A₁ b₁ Q)

/-- `integer_program_value A₁ b₁ c Q` is the supremum of the linear objective over the feasible
set `Q ∩ {x | A₁ x ≤ b¹}`. -/
theorem integer_program_value_eq_sSup
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    integer_program_value A₁ b₁ c Q =
      sSup
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          lagrangian_integer_feasible_set A₁ b₁ Q) :=
  rfl

/-- Enlarging the base set from `Q` to `R` can only increase the extended-real
integer-program value for fixed constraints `A₁ x ≤ b₁` and objective `c`. -/
theorem LagrangianRelaxation.integerProgramValue_mono
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    {Q R : Set (Fin n → ℝ)}
    (hQR : Q ⊆ R) :
    integer_program_value A₁ b₁ c Q ≤ integer_program_value A₁ b₁ c R := by
  rw [integer_program_value_eq_sSup, integer_program_value_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxQ, hxA⟩ := mem_lagrangian_integer_feasible_set_iff.mp hx
  exact le_sSup ⟨x, mem_lagrangian_integer_feasible_set_iff.mpr ⟨hQR hxQ, hxA⟩, rfl⟩

/-- The value `z_LR(λ)` of the Lagrangian relaxation
`max { c x + λ (b¹ - A₁ x) | x ∈ Q }`, represented in `EReal` so that unbounded-above
relaxations have value `⊤ = +∞`. -/
noncomputable def lagrangian_relaxation_value
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) : EReal :=
  sSup
    ((fun x : Fin n → ℝ ↦
        ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal)) '' Q)

/-- `lagrangian_relaxation_value A₁ b₁ c Q λ` unfolds to the supremum of the penalized objective
over the base set `Q`. -/
theorem lagrangian_relaxation_value_eq_sSup
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) :
    lagrangian_relaxation_value A₁ b₁ c Q lam =
      sSup
        ((fun x : Fin n → ℝ ↦
            ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal)) '' Q) :=
  rfl

/-- Every point of `Q` contributes one candidate value to `z_LR(λ)`. -/
theorem lagrangian_objective_le_lagrangian_relaxation_value
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ Q) :
    ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal) ≤
      lagrangian_relaxation_value A₁ b₁ c Q lam := by
  -- Unfold `z_LR(λ)` and insert `x` as one admissible point of the supremum set.
  rw [lagrangian_relaxation_value_eq_sSup]
  exact le_sSup ⟨x, hx, rfl⟩

namespace LagrangianRelaxation

/-- At a point `x ∈ Q` with zero slack `b - A *ᵥ x`, the unpenalized objective is at most
the Lagrangian relaxation value for every multiplier `lam`. -/
theorem objective_le_relaxationValue_of_slack_eq_zero
    (A : Matrix (Fin m₁) (Fin n) ℝ)
    (b : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ Q)
    (hslack : b - A *ᵥ x = 0) :
    ((c ⬝ᵥ x : ℝ) : EReal) ≤ lagrangian_relaxation_value A b c Q lam := by
  simpa [hslack] using lagrangian_objective_le_lagrangian_relaxation_value A b c Q lam hx

end LagrangianRelaxation

/-- A feasible point has nonnegative Lagrangian penalty whenever the multiplier vector is
componentwise nonnegative. -/
theorem objective_le_lagrangian_objective_of_mem_feasible
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam)
    {x : Fin n → ℝ}
    (hx : x ∈ lagrangian_integer_feasible_set A₁ b₁ Q) :
    c ⬝ᵥ x ≤ c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
  have hslack : 0 ≤ b₁ - A₁ *ᵥ x := fun i ↦ sub_nonneg.mpr (hx.2 i)
  exact le_add_of_nonneg_right <| dotProduct_nonneg_of_nonneg hlam hslack

/-- Every feasible point of the integer program contributes a value bounded above by `z_LR(λ)`. -/
theorem objective_le_lagrangian_relaxation_value_of_mem_feasible
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam)
    {x : Fin n → ℝ}
    (hx : x ∈ lagrangian_integer_feasible_set A₁ b₁ Q) :
    ((c ⬝ᵥ x : ℝ) : EReal) ≤ lagrangian_relaxation_value A₁ b₁ c Q lam := by
  -- First compare the plain objective to the penalized objective in `ℝ`.
  have hobjective :
      c ⬝ᵥ x ≤ c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) :=
    objective_le_lagrangian_objective_of_mem_feasible A₁ b₁ c Q lam hlam hx
  -- Cast that inequality once to `EReal`, then use the relaxation supremum bound.
  exact
    (show ((c ⬝ᵥ x : ℝ) : EReal) ≤
        ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal) by
      exact_mod_cast hobjective).trans
      (lagrangian_objective_le_lagrangian_relaxation_value A₁ b₁ c Q lam hx.1)

/-- A nonnegative multiplier vector yields a Lagrangian upper bound on the integer-program value. -/
theorem integer_program_value_le_lagrangian_relaxation_value
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam) :
    integer_program_value A₁ b₁ c Q ≤ lagrangian_relaxation_value A₁ b₁ c Q lam := by
  -- Rewrite `z_I` as a supremum over feasible-point objective values.
  rw [integer_program_value_eq_sSup]
  -- Bound each witness in that image set by the pointwise weak-duality estimate.
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact objective_le_lagrangian_relaxation_value_of_mem_feasible A₁ b₁ c Q lam hlam hx

/-- For every multiplier vector `λ ∈ ℝ_+^{m₁}`, the Lagrangian relaxation value `z_LR(λ)`
is an upper bound on the integer-program value `z_I`. -/
theorem lagrangian_relaxation_value_ge_integer_program_value
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (hlam : 0 ≤ lam) :
    lagrangian_relaxation_value A₁ b₁ c Q lam ≥ integer_program_value A₁ b₁ c Q :=
  integer_program_value_le_lagrangian_relaxation_value A₁ b₁ c Q lam hlam

/-- The Lagrangian fathoming test for a branch-and-bound node with base set `Q` holds when its
extended-real relaxation value at `lam` is at most the real incumbent. -/
def lagrangian_fathoms_node
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (incumbent : ℝ) : Prop :=
  lagrangian_relaxation_value A₁ b₁ c Q lam ≤ (incumbent : EReal)

/-- If the Lagrangian multiplier is componentwise nonnegative and the relaxation value is at
most the incumbent, then the node's integer-program maximization value is at most the incumbent.
The Lagrangian upper bound can thus be used in place of the usual LP bound for fathoming. -/
theorem lagrangian_fathoms_node_spec
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    (incumbent : ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hfathom : lagrangian_fathoms_node A₁ b₁ c Q lam incumbent) :
    integer_program_value A₁ b₁ c Q ≤ (incumbent : EReal) :=
  le_trans (lagrangian_relaxation_value_ge_integer_program_value A₁ b₁ c Q lam hlam) hfathom


end Proposition81

open scoped BigOperators

section

variable {m₁ n : ℕ}
variable (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (b₁ : Fin m₁ → ℝ) (c : Fin n → ℝ)
variable (Q : Set (Fin n → ℝ))

/-- The penalized objective of the Lagrangian relaxation `LR(λ)` evaluated at `x`. -/
def lagrangian_relaxation_objective
    (lam : Fin m₁ → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x)

/-- `IsOptimalLagrangianRelaxationSolution A₁ b₁ c Q λ x_star` means that `x_star ∈ Q` and
maximizes the Lagrangian-relaxation objective of `LR(λ)` over `Q`. -/
def IsOptimalLagrangianRelaxationSolution
    (lam : Fin m₁ → ℝ)
    (x_star : Fin n → ℝ) : Prop :=
  x_star ∈ Q ∧ IsMaxOn (lagrangian_relaxation_objective A₁ b₁ c lam) Q x_star

/-- A point optimizes the relaxation exactly when it belongs to the base set and its penalized
objective dominates that of every point in the base set at the same multiplier. -/
theorem isOptimalLagrangianRelaxationSolution_iff
    (lam : Fin m₁ → ℝ)
    (x_star : Fin n → ℝ) :
    IsOptimalLagrangianRelaxationSolution A₁ b₁ c Q lam x_star ↔
      x_star ∈ Q ∧
        ∀ x ∈ Q,
          lagrangian_relaxation_objective A₁ b₁ c lam x ≤
            lagrangian_relaxation_objective A₁ b₁ c lam x_star :=
  Iff.rfl

/-- An optimizer of the Lagrangian relaxation belongs to its base set. -/
theorem IsOptimalLagrangianRelaxationSolution.mem
    {lam : Fin m₁ → ℝ}
    {x_star : Fin n → ℝ}
    (hx_star_opt : IsOptimalLagrangianRelaxationSolution A₁ b₁ c Q lam x_star) :
    x_star ∈ Q :=
  hx_star_opt.1

/-- At a fixed multiplier, every point in the base set has penalized objective at most
that of an optimizer. -/
theorem IsOptimalLagrangianRelaxationSolution.objective_le
    {lam : Fin m₁ → ℝ}
    {x_star x : Fin n → ℝ}
    (hx_star_opt : IsOptimalLagrangianRelaxationSolution A₁ b₁ c Q lam x_star)
    (hx : x ∈ Q) :
    lagrangian_relaxation_objective A₁ b₁ c lam x ≤
      lagrangian_relaxation_objective A₁ b₁ c lam x_star :=
  isMaxOn_iff.mp hx_star_opt.2 x hx

/-- At a fixed point `x`, the change in the penalized objective between two multipliers is the
pairing of the slack vector `b₁ - A₁ *ᵥ x` with the multiplier difference. -/
lemma lagrangian_relaxation_objective_eq_add_slack_sum
    (lam lam_star : Fin m₁ → ℝ)
    (x : Fin n → ℝ) :
    lagrangian_relaxation_objective A₁ b₁ c lam x =
      lagrangian_relaxation_objective A₁ b₁ c lam_star x +
        ∑ i, (b₁ - A₁ *ᵥ x) i * (lam i - lam_star i) := by
  have hlam : lam = lam_star + (lam - lam_star) := by
    ext i
    simp
  have hsplit :
      lam ⬝ᵥ (b₁ - A₁ *ᵥ x) =
        lam_star ⬝ᵥ (b₁ - A₁ *ᵥ x) +
          ∑ i, (b₁ - A₁ *ᵥ x) i * (lam i - lam_star i) := by
    -- Commute the dot product once so `dotProduct_add` applies directly to the multiplier split.
    calc
      lam ⬝ᵥ (b₁ - A₁ *ᵥ x)
          = (b₁ - A₁ *ᵥ x) ⬝ᵥ lam := by
              rw [dotProduct_comm]
      _ = (b₁ - A₁ *ᵥ x) ⬝ᵥ (lam_star + (lam - lam_star)) := by
            exact congrArg (fun t : Fin m₁ → ℝ ↦ (b₁ - A₁ *ᵥ x) ⬝ᵥ t) hlam
      _ = (b₁ - A₁ *ᵥ x) ⬝ᵥ lam_star + (b₁ - A₁ *ᵥ x) ⬝ᵥ (lam - lam_star) := by
            rw [dotProduct_add]
      _ = lam_star ⬝ᵥ (b₁ - A₁ *ᵥ x) + (b₁ - A₁ *ᵥ x) ⬝ᵥ (lam - lam_star) := by
            rw [dotProduct_comm (b₁ - A₁ *ᵥ x) lam_star]
      _ = lam_star ⬝ᵥ (b₁ - A₁ *ᵥ x) +
            ∑ i, (b₁ - A₁ *ᵥ x) i * (lam i - lam_star i) := by
            rfl
  -- Expand `λ` around `λ_star` and isolate the slack-dependent increment.
  calc
    lagrangian_relaxation_objective A₁ b₁ c lam x
        = c ⬝ᵥ x +
            (lam_star ⬝ᵥ (b₁ - A₁ *ᵥ x) +
              ∑ i, (b₁ - A₁ *ᵥ x) i * (lam i - lam_star i)) := by
            rw [lagrangian_relaxation_objective, hsplit]
    _ = lagrangian_relaxation_objective A₁ b₁ c lam_star x +
          ∑ i, (b₁ - A₁ *ᵥ x) i * (lam i - lam_star i) := by
          simp [lagrangian_relaxation_objective, add_assoc]

/-- If `x_star` maximizes the penalized objective over `Q` at `lam_star`, its slack vector
`b₁ - A₁ *ᵥ x_star` is a subgradient of the Lagrangian relaxation value at `lam_star`
on the nonnegative orthant. -/
theorem lagrangian_relaxation_slack_is_subgradient
    (lam_star : Fin m₁ → ℝ)
    (x_star : Fin n → ℝ)
    (hx_star_opt :
      IsOptimalLagrangianRelaxationSolution A₁ b₁ c Q lam_star x_star) :
    ReasLib.Analysis.Convex.is_subgradient_on
      (lagrangian_relaxation_value A₁ b₁ c Q)
      (Set.Ici (0 : Fin m₁ → ℝ))
      lam_star
      (b₁ - A₁ *ᵥ x_star) := by
  intro lam hlam
  have hxQ : x_star ∈ Q := hx_star_opt.mem
  have hvalueUpper :
      lagrangian_relaxation_value A₁ b₁ c Q lam_star ≤
        ((lagrangian_relaxation_objective A₁ b₁ c lam_star x_star : ℝ) : EReal) := by
    -- Bound every point of the defining supremum by optimality of `x_star` at `lam_star`.
    rw [lagrangian_relaxation_value_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨x, hxQ', rfl⟩
    have hobjective :
        lagrangian_relaxation_objective A₁ b₁ c lam_star x ≤
          lagrangian_relaxation_objective A₁ b₁ c lam_star x_star :=
      IsOptimalLagrangianRelaxationSolution.objective_le A₁ b₁ c Q hx_star_opt hxQ'
    exact EReal.coe_le_coe hobjective
  have hvalueEq :
      lagrangian_relaxation_value A₁ b₁ c Q lam_star =
        ((lagrangian_relaxation_objective A₁ b₁ c lam_star x_star : ℝ) : EReal) := by
    -- The optimizer both attains the supremum and is itself one candidate in the supremum set.
    apply le_antisymm
    · exact hvalueUpper
    · exact lagrangian_objective_le_lagrangian_relaxation_value A₁ b₁ c Q lam_star hxQ
  have hobjectiveLower :
      ((lagrangian_relaxation_objective A₁ b₁ c lam x_star : ℝ) : EReal) ≤
        lagrangian_relaxation_value A₁ b₁ c Q lam := by
    -- Evaluate the relaxation at the fixed optimizer `x_star` to obtain the comparison lower bound.
    exact lagrangian_objective_le_lagrangian_relaxation_value A₁ b₁ c Q lam hxQ
  have hobjectiveAffine :
      ((lagrangian_relaxation_objective A₁ b₁ c lam x_star : ℝ) : EReal) =
        lagrangian_relaxation_value A₁ b₁ c Q lam_star +
          ((∑ i, (b₁ - A₁ *ᵥ x_star) i * (lam i - lam_star i) : ℝ) : EReal) := by
    -- Rewrite the objective at `lam` as the base objective at `lam_star` plus the slack-gap term.
    calc
      ((lagrangian_relaxation_objective A₁ b₁ c lam x_star : ℝ) : EReal)
          = ((lagrangian_relaxation_objective A₁ b₁ c lam_star x_star +
                ∑ i, (b₁ - A₁ *ᵥ x_star) i * (lam i - lam_star i) : ℝ) : EReal) := by
              exact congrArg (fun t : ℝ ↦ (t : EReal))
                (lagrangian_relaxation_objective_eq_add_slack_sum
                  A₁ b₁ c lam lam_star x_star)
      _ = ((lagrangian_relaxation_objective A₁ b₁ c lam_star x_star : ℝ) : EReal) +
            ((∑ i, (b₁ - A₁ *ᵥ x_star) i * (lam i - lam_star i) : ℝ) : EReal) := by
            rw [EReal.coe_add]
      _ = lagrangian_relaxation_value A₁ b₁ c Q lam_star +
            ((∑ i, (b₁ - A₁ *ᵥ x_star) i * (lam i - lam_star i) : ℝ) : EReal) := by
            rw [← hvalueEq]
  -- The subgradient inequality is now the comparison lower bound followed by the affine rewrite.
  calc
    lagrangian_relaxation_value A₁ b₁ c Q lam
        ≥ ((lagrangian_relaxation_objective A₁ b₁ c lam x_star : ℝ) : EReal) :=
      hobjectiveLower
    _ = lagrangian_relaxation_value A₁ b₁ c Q lam_star +
          ((∑ i, (b₁ - A₁ *ᵥ x_star) i * (lam i - lam_star i) : ℝ) : EReal) :=
      hobjectiveAffine

end

namespace LagrangianRelaxation

/-- At a fixed multiplier, the relaxation value is `⊤` if the penalized objective along a
sequence in `Q` is bounded below by an affine function of the index with positive slope. -/
theorem relaxationValue_eq_top_of_linear_growth
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) (lam : Fin m → ℝ) (u : ℕ → (Fin n → ℝ))
    (a d : ℝ) (ha : 0 < a) (hu : ∀ N, u N ∈ Q)
    (hgrowth : ∀ N : ℕ, a * (N : ℝ) + d ≤ lagrangian_relaxation_objective A b c lam (u N)) :
    lagrangian_relaxation_value A b c Q lam = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨N, hN⟩ := exists_nat_gt ((y - d) / a)
  have hlt : y < a * (N : ℝ) + d := by
    have hmul := (div_lt_iff₀ ha).mp hN
    rw [mul_comm (N : ℝ) a] at hmul
    exact sub_lt_iff_lt_add.mp hmul
  exact lt_of_lt_of_le
    (EReal.coe_lt_coe_iff.mpr (hlt.trans_le (hgrowth N)))
    (lagrangian_objective_le_lagrangian_relaxation_value A b c Q lam (hu N))

/-- The extended-real value of maximizing the linear objective over the points of `Q`
satisfying `A *ᵥ x ≤ b` is `⊥` exactly when that feasible set is empty. -/
theorem integerProgramValue_eq_bot_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    integer_program_value A b c Q = ⊥ ↔ lagrangian_integer_feasible_set A b Q = ∅ := by
  rw [integer_program_value_eq_sSup]
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have hle : ((c ⬝ᵥ x : ℝ) : EReal) ≤
        sSup ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          lagrangian_integer_feasible_set A b Q) :=
      le_sSup ⟨x, hx, rfl⟩
    rw [h] at hle
    exact (EReal.bot_lt_coe _).not_ge hle
  · intro h
    simp [h]

section

variable {m₁ n : ℕ}

/-- The feasible region obtained by imposing `A₁ x ≤ b₁` on the convex hull of `Q`. -/
abbrev convexHullFeasibleSet
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (Q : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  lagrangian_integer_feasible_set A₁ b₁ (convexHull ℝ Q)

/-- Membership in the convexified feasible region means belonging to `convexHull ℝ Q`
and satisfying the complicating inequalities `A₁ x ≤ b₁`. -/
theorem mem_convexHullFeasibleSet_iff
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ}
    {b₁ : Fin m₁ → ℝ}
    {Q : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ convexHullFeasibleSet A₁ b₁ Q ↔
      x ∈ convexHull ℝ Q ∧ A₁ *ᵥ x ≤ b₁ := by
  rw [convexHullFeasibleSet, mem_lagrangian_integer_feasible_set_iff]

/-- The extended-real infimum of the Lagrangian relaxation values over nonnegative
multipliers for `A₁ x ≤ b₁` with base set `Q`. Values in `EReal` include infeasible
and unbounded-above relaxations. -/
noncomputable def dualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) : EReal :=
  sInf
    ((fun lam : Fin m₁ → ℝ ↦
        lagrangian_relaxation_value A₁ b₁ c Q lam) ''
      Set.Ici (0 : Fin m₁ → ℝ))

/-- The Lagrangian dual value unfolds to the infimum of the relaxation values over
nonnegative multipliers, evaluated on the original base set `Q`. -/
theorem dualValue_eq_sInf
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    dualValue A₁ b₁ c Q =
      sInf
        ((fun lam : Fin m₁ → ℝ ↦
            lagrangian_relaxation_value A₁ b₁ c Q lam) ''
          Set.Ici (0 : Fin m₁ → ℝ)) :=
  rfl

/-- At any multiplier, the penalized objective at a point of `convexHull ℝ Q` is
bounded above by the relaxation value over `Q`. -/
theorem objective_le_relaxationValue_of_mem_convexHull
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ Q) :
    ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal) ≤
      lagrangian_relaxation_value A₁ b₁ c Q lam := by
  let α : Fin n → ℝ := c - lam ᵥ* A₁
  let linearObjective : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ α
  have hlinearObjectiveConvex : ConvexOn ℝ Set.univ linearObjective := by
    simpa [linearObjective] using
      (LinearMap.convexOn linearObjective (s := Set.univ) convex_univ)
  have hpenalizedConvex :
      ConvexOn ℝ Set.univ (fun y : Fin n → ℝ ↦ linearObjective y + lam ⬝ᵥ b₁) := by
    simpa using! hlinearObjectiveConvex.add_const (lam ⬝ᵥ b₁)
  -- A convex objective on `conv(Q)` is bounded above by one of its values on `Q`.
  obtain ⟨y, hyQ, hxy⟩ :=
    ConvexOn.exists_ge_of_mem_convexHull hpenalizedConvex
      (show Q ⊆ Set.univ by intro z hz; trivial)
      hx
  have hx_penalized :
      linearObjective x + lam ⬝ᵥ b₁ =
        c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
    calc
      linearObjective x + lam ⬝ᵥ b₁ =
          (c - lam ᵥ* A₁) ⬝ᵥ x + lam ⬝ᵥ b₁ := by
            rfl
      _ = (c ⬝ᵥ x - (lam ᵥ* A₁) ⬝ᵥ x) + lam ⬝ᵥ b₁ := by
            rw [sub_dotProduct]
      _ = c ⬝ᵥ x + (lam ⬝ᵥ b₁ - lam ⬝ᵥ (A₁ *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec]
            ring
      _ = c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) := by
            rw [dotProduct_sub]
  have hy_penalized :
      linearObjective y + lam ⬝ᵥ b₁ =
        c ⬝ᵥ y + lam ⬝ᵥ (b₁ - A₁ *ᵥ y) := by
    calc
      linearObjective y + lam ⬝ᵥ b₁ =
          (c - lam ᵥ* A₁) ⬝ᵥ y + lam ⬝ᵥ b₁ := by
            rfl
      _ = (c ⬝ᵥ y - (lam ᵥ* A₁) ⬝ᵥ y) + lam ⬝ᵥ b₁ := by
            rw [sub_dotProduct]
      _ = c ⬝ᵥ y + (lam ⬝ᵥ b₁ - lam ⬝ᵥ (A₁ *ᵥ y)) := by
            rw [Matrix.dotProduct_mulVec]
            ring
      _ = c ⬝ᵥ y + lam ⬝ᵥ (b₁ - A₁ *ᵥ y) := by
            rw [dotProduct_sub]
  have hy_relax :
      ((linearObjective y + lam ⬝ᵥ b₁ : ℝ) : EReal) ≤
        lagrangian_relaxation_value A₁ b₁ c Q lam := by
    -- Reinsert the witness `y ∈ Q` into the defining supremum for `z_LR(λ)`.
    rw [hy_penalized]
    exact lagrangian_objective_le_lagrangian_relaxation_value A₁ b₁ c Q lam hyQ
  -- Cast the convexity comparison to `EReal`, then rewrite back to the penalized objective.
  have hx_relax :
      ((linearObjective x + lam ⬝ᵥ b₁ : ℝ) : EReal) ≤
        lagrangian_relaxation_value A₁ b₁ c Q lam := by
    exact
      (show ((linearObjective x + lam ⬝ᵥ b₁ : ℝ) : EReal) ≤
          ((linearObjective y + lam ⬝ᵥ b₁ : ℝ) : EReal) by
        exact_mod_cast hxy).trans hy_relax
  simpa [hx_penalized] using hx_relax

/-- Convexifying the base set preserves the Lagrangian relaxation value because the
penalized objective is affine. -/
theorem relaxationValue_eq_convexHull
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (lam : Fin m₁ → ℝ) :
    lagrangian_relaxation_value A₁ b₁ c Q lam =
      lagrangian_relaxation_value A₁ b₁ c (convexHull ℝ Q) lam := by
  apply le_antisymm
  · -- Enlarging the candidate set can only increase the supremum.
    rw [lagrangian_relaxation_value_eq_sSup, lagrangian_relaxation_value_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_sSup ⟨x, subset_convexHull ℝ Q hx, rfl⟩
  · -- Every convexified candidate is already bounded by the original relaxation value.
    rw [lagrangian_relaxation_value_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact
      objective_le_relaxationValue_of_mem_convexHull
        A₁ b₁ c Q lam hx

/-- The supremum of the objective over the convexified feasible region is bounded
above by the Lagrangian dual value on `Q`. -/
theorem convexHullValue_le_dualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ)) :
    integer_program_value A₁ b₁ c (convexHull ℝ Q) ≤
      dualValue A₁ b₁ c Q := by
  rw [dualValue_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  change _ ≤ lagrangian_relaxation_value A₁ b₁ c Q lam
  rw [relaxationValue_eq_convexHull A₁ b₁ c Q lam]
  exact integer_program_value_le_lagrangian_relaxation_value A₁ b₁ c (convexHull ℝ Q) lam hlam

end

end LagrangianRelaxation

end
