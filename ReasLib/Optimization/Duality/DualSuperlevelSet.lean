/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Duality.Lagrangian
public import ReasLib.Optimization.Constraints.StrictFeasibilityMargin
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounds on Lagrangian dual superlevel sets

The superlevel set at `μ` consists of nonnegative multipliers whose Lagrangian
dual value is at least `μ`. A strictly feasible primal point bounds both the
sum of the multiplier coordinates and their Euclidean norm by the difference
between the point's objective value and `μ`, divided by its strict-feasibility
margin.
-/

noncomputable section

open scoped BigOperators

universe u

@[expose] public section

variable {E : Type u} {m : ℕ}

/-- The dual-objective superlevel set `S_μ = {λ ∈ ℝ₊^m : q(λ) ≥ μ}` for the inequality-constrained
problem with ambient set `X`, objective `f`, and constraint family `g`. -/
def dual_objective_superlevel_set
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam |
    (∀ i : Fin m, 0 ≤ lam i) ∧
      (μ : EReal) ≤ lagrangian_dual_objective X f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam}

-- Proof sketch: unfold `dual_objective_superlevel_set`; membership is exactly coordinatewise
-- nonnegativity together with the dual-objective lower bound `μ ≤ q(λ)`.
/-- Membership in `dual_objective_superlevel_set X f g μ` means that `λ` is coordinatewise
nonnegative and satisfies `μ ≤ q(λ)`. -/
@[simp] theorem mem_dual_objective_superlevel_set
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ} {lam : (EuclideanSpace ℝ (Fin m))} :
    lam ∈ dual_objective_superlevel_set X f g μ ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
        (μ : EReal) ≤ lagrangian_dual_objective X f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam := by
  rfl

/-- At a strictly feasible point, the coordinate sum of a dual-objective superlevel
multiplier is bounded by the objective gap divided by the strict-feasibility margin. -/
lemma sum_le_div_strict_feasibility_margin
    [NeZero m]
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ}
    {xBar : E} {lam : (EuclideanSpace ℝ (Fin m))}
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    (∑ i, lam i) ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  rcases (mem_dual_objective_superlevel_set.mp hLam) with ⟨hnonneg, hμ_le⟩
  have hmargin_pos : 0 < strict_feasibility_margin g xBar :=
    strict_feasibility_margin_pos (g := g) hgBar
  have hq_le :
      lagrangian_dual_objective X f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam ≤
        ((lagrangian f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam xBar : ℝ) : EReal) := by
    -- Evaluate the infimum defining `q(λ)` at the witness `xBar ∈ X`.
    rw [lagrangian_dual_objective_eq_sInf]
    exact sInf_le (Set.mem_image_of_mem
      (fun x : E ↦ ((lagrangian f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam x : ℝ) : EReal)) hxBar)
  have hμ_le_lagrangian :
      (μ : EReal) ≤ ((lagrangian f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam xBar : ℝ) : EReal) :=
    le_trans hμ_le hq_le
  have hμ_le_real : μ ≤ lagrangian f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x)) lam xBar := by
    exact_mod_cast hμ_le_lagrangian
  have hweighted_le : ∑ i, lam i * (-g i xBar) ≤ f xBar - μ := by
    -- Rearrange the Lagrangian inequality as `-∑ λ_i g_i(xBar) ≤ f(xBar) - μ`.
    have hμ_le_real' : μ ≤ f xBar + ∑ i, lam i * g i xBar := by
      simpa [lagrangian_apply, dotProduct] using hμ_le_real
    have hneg_sum_le : -(∑ i, lam i * g i xBar) ≤ f xBar - μ := by
      linarith
    simpa using hneg_sum_le
  have hmargin_mul_sum :
      strict_feasibility_margin g xBar * ∑ i, lam i ≤
        ∑ i, lam i * (-g i xBar) := by
    -- Compare termwise using that every slack dominates the common minimum margin.
    calc
      strict_feasibility_margin g xBar * ∑ i, lam i
          = ∑ i, strict_feasibility_margin g xBar * lam i := by
              rw [Finset.mul_sum]
      _ ≤ ∑ i, lam i * (-g i xBar) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hmul :
            strict_feasibility_margin g xBar * lam i ≤
              (-g i xBar) * lam i :=
          mul_le_mul_of_nonneg_right
            (strict_feasibility_margin_le_neg_constraint (g := g) (xBar := xBar) i)
            (hnonneg i)
        simpa [mul_comm] using hmul
  -- Divide by the positive margin to recover the bound on `∑ i, lam i`.
  refine (le_div_iff₀ hmargin_pos).mpr ?_
  calc
    (∑ i, lam i) * strict_feasibility_margin g xBar
        = strict_feasibility_margin g xBar * ∑ i, lam i := by ring
    _ ≤ ∑ i, lam i * (-g i xBar) := hmargin_mul_sum
    _ ≤ f xBar - μ := hweighted_le

/-- At a strictly feasible point of the primal set, the Euclidean norm of every
dual-objective superlevel multiplier is bounded by the objective gap divided by the
strict-feasibility margin. -/
theorem norm_le_div_strict_feasibility_margin
    [NeZero m]
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) (xBar : E) (lam : (EuclideanSpace ℝ (Fin m)))
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    ‖lam‖ ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  rcases (mem_dual_objective_superlevel_set.mp hLam) with ⟨hnonneg, -⟩
  -- First bound the coordinate sum, then use `ℓ₂ ≤ ℓ₁` on `ℝ₊^m`.
  calc
    ‖lam‖ ≤ ∑ i, lam i := norm_le_sum_coords_of_nonneg hnonneg
    _ ≤ (f xBar - μ) / strict_feasibility_margin g xBar :=
      sum_le_div_strict_feasibility_margin
        (hxBar := hxBar) (hgBar := hgBar) hLam
