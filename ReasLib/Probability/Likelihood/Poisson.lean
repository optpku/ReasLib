/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Optimization.Duality.FeasibleSet
import Mathlib.Tactic.Linarith

/-!
# Poisson likelihoods for linear inverse problems

This module defines the Poisson negative log-likelihood for predictions
`K f` and the data-weighted log sum used on the fixed-mass constraint set.
Admissible vectors are nonnegative with strictly positive predictions.
The fixed-mass constraint set is convex, and an admissible exact fit to
strictly positive data minimizes the negative log-likelihood.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

public section

noncomputable section

namespace PoissonInverse

open scoped BigOperators

/-- The real-valued variable part of the Poisson negative log-likelihood for
predictions `Kf` and real observation weights `d`, summed over the observation coordinates. -/
def negLogLikelihood
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun f ↦
    ∑ i : Fin m,
      (Matrix.mulVec K f i - d i * Real.log (Matrix.mulVec K f i))

/-- The defining finite-sum formula for `PoissonInverse.negLogLikelihood`. -/
theorem negLogLikelihood_def
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n)) :
    negLogLikelihood K d f =
      ∑ i : Fin m,
        (Matrix.mulVec K f i - d i * Real.log (Matrix.mulVec K f i)) := by
  -- Expand the objective to its defining finite sum.
  rfl

/-- The Poisson log-likelihood objective given by the sum of logarithms of the
forward predictions under `K`, weighted by the corresponding data coordinates `d`. -/
def logLikelihood
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun f ↦
    ∑ i : Fin m, d i * Real.log (Matrix.mulVec K f i)

/-- The log-likelihood at `f` equals the finite sum of the logarithms of its
forward coordinates weighted by `d`. -/
theorem logLikelihood_def
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n)) :
    logLikelihood K d f =
      ∑ i : Fin m, d i * Real.log (Matrix.mulVec K f i) := by
  -- Expand `logLikelihood` to its defining finite sum.
  rfl

/-- The admissible set for the Poisson inverse objective consists of
nonnegative feasible vectors whose forward data under `K` are strictly
positive. -/
def admissibleSet
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {f : EuclideanSpace ℝ (Fin n) |
    f ∈ dual_problem_feasible_set n ∧
      ∀ i : Fin m, 0 < Matrix.mulVec K f i}

/-- Membership in `PoissonInverse.admissibleSet` is exactly the conjunction of
nonnegative feasibility and strictly positive forward data. -/
@[simp] theorem mem_admissibleSet_iff
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    f ∈ admissibleSet K ↔
      f ∈ dual_problem_feasible_set n ∧
        ∀ i : Fin m, 0 < Matrix.mulVec K f i := by
  -- Unpack the set membership into the defining conjunction.
  rfl

/-- A point in the nonnegative orthant with strictly positive forward data belongs to
`PoissonInverse.admissibleSet`. -/
theorem mem_admissibleSet_of_feasible_of_forwardPos
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (hf_feasible : f ∈ dual_problem_feasible_set n)
    (hf_pos : ∀ i : Fin m, 0 < Matrix.mulVec K f i) :
    f ∈ admissibleSet K := by
  -- Build admissibility from its two defining components.
  rw [mem_admissibleSet_iff]
  exact ⟨hf_feasible, hf_pos⟩

/-- Any point in `PoissonInverse.admissibleSet` lies in the nonnegative orthant. -/
theorem feasible_of_mem_admissibleSet
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ admissibleSet K) :
    f ∈ dual_problem_feasible_set n := by
  -- Project the feasibility component from admissibility.
  exact (mem_admissibleSet_iff K f).mp hf |>.1

/-- Any point in `PoissonInverse.admissibleSet` has strictly positive forward
data under `K`. -/
theorem forwardPos_of_mem_admissibleSet
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ admissibleSet K) :
    ∀ i : Fin m, 0 < Matrix.mulVec K f i := by
  -- Project the forward-positivity component from admissibility.
  exact (mem_admissibleSet_iff K f).mp hf |>.2

/-- The constraint set for maximizing the Poisson log-likelihood consists of
nonnegative points with strictly positive forward data under `K` and total
forward mass equal to the total mass of `d`. -/
def logLikelihoodConstraintSet
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {f : EuclideanSpace ℝ (Fin n) |
    f ∈ admissibleSet K ∧
      ∑ i : Fin m, Matrix.mulVec K f i = ∑ i : Fin m, d i}

/-- A point lies in the log-likelihood constraint set exactly when it is
admissible for `K` and its forward coordinates sum to the same mass as `d`. -/
@[simp] theorem mem_logLikelihoodConstraintSet_iff
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n)) :
    f ∈ logLikelihoodConstraintSet K d ↔
      f ∈ admissibleSet K ∧
        ∑ i : Fin m, Matrix.mulVec K f i = ∑ i : Fin m, d i :=
  Iff.rfl

/-- A point belongs to the Poisson log-likelihood constraint set exactly when it is
nonnegative, its forward coordinates under `K` are strictly positive, and their sum
equals the sum of the data coordinates. -/
theorem mem_logLikelihoodConstraintSet
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n)) :
    f ∈ logLikelihoodConstraintSet K d ↔
      f ∈ dual_problem_feasible_set n ∧
        (∀ i : Fin m, 0 < Matrix.mulVec K f i) ∧
          ∑ i : Fin m, Matrix.mulVec K f i = ∑ i : Fin m, d i := by
  rw [PoissonInverse.mem_logLikelihoodConstraintSet_iff, PoissonInverse.mem_admissibleSet_iff]
  constructor
  · rintro ⟨hfeasible, hmass⟩
    exact ⟨hfeasible.1, hfeasible.2, hmass⟩
  · rintro ⟨hfeasible, hforward, hmass⟩
    exact ⟨⟨hfeasible, hforward⟩, hmass⟩

/-- The Poisson log-likelihood constraint set is convex. It intersects the nonnegative
orthant with strict linear forward-positivity inequalities and an affine mass constraint. -/
theorem convex_logLikelihoodConstraintSet
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (logLikelihoodConstraintSet K d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_logLikelihoodConstraintSet K d] at hx hy ⊢
  rcases hx with ⟨hx_feasible, hx_forward, hx_mass⟩
  rcases hy with ⟨hy_feasible, hy_forward, hy_mass⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_dual_problem_feasible_set] at hx_feasible hy_feasible ⊢
    intro k
    have hxk := hx_feasible k
    have hyk := hy_feasible k
    change 0 ≤ a * x k + b * y k
    nlinarith
  · intro i
    have hx_pos : 0 < Matrix.mulVec K x i := hx_forward i
    have hy_pos : 0 < Matrix.mulVec K y i := hy_forward i
    calc
      0 < a * Matrix.mulVec K x i + b * Matrix.mulVec K y i := by
            by_cases ha0 : a = 0
            · have hb1 : b = 1 := by nlinarith [hab, ha0]
              simpa [ha0, hb1] using hy_pos
            · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              by_cases hb0 : b = 0
              · have ha1 : a = 1 := by nlinarith [hab, hb0]
                simpa [hb0, ha1] using hx_pos
              · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
                exact add_pos (mul_pos hapos hx_pos) (mul_pos hbpos hy_pos)
      _ = Matrix.mulVec K (a • x + b • y) i := by
            simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  · calc
      ∑ i : Fin m, Matrix.mulVec K (a • x + b • y) i
          = a * ∑ i : Fin m, Matrix.mulVec K x i + b * ∑ i : Fin m, Matrix.mulVec K y i := by
              simp [Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = a * ∑ i : Fin m, d i + b * ∑ i : Fin m, d i := by
            rw [hx_mass, hy_mass]
      _ = ∑ i : Fin m, d i := by
            rw [← add_mul, hab, one_mul]

/-- Every point in the log-likelihood constraint set is admissible for `K`. -/
theorem admissible_of_mem_logLikelihoodConstraintSet
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ logLikelihoodConstraintSet K d) :
    f ∈ admissibleSet K :=
  (mem_logLikelihoodConstraintSet_iff K d f).mp hf |>.1

/-- At a point in the log-likelihood constraint set, the sum of the forward
coordinates equals the sum of the data coordinates. -/
theorem sum_mulVec_eq_sum_data_of_mem_logLikelihoodConstraintSet
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ logLikelihoodConstraintSet K d) :
    ∑ i : Fin m, Matrix.mulVec K f i = ∑ i : Fin m, d i :=
  (mem_logLikelihoodConstraintSet_iff K d f).mp hf |>.2

/-- For a positive observation `a`, the scalar Poisson negative log-likelihood term
`b - a * Real.log b` over positive predictions `b` is minimized at `b = a`. -/
theorem poissonTerm_self_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - a * Real.log a ≤ b - a * Real.log b := by
  -- Apply the standard logarithm bound to the positive ratio `b / a`.
  have hlog : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hscaled : a * Real.log (b / a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left hlog ha.le
  have hratio : a * (b / a - 1) = b - a := by
    rw [mul_sub, mul_one, mul_comm a (b / a), div_mul_cancel₀ b ha.ne']
  have hlogDiv : a * (Real.log b - Real.log a) ≤ b - a := by
    simpa [Real.log_div hb.ne' ha.ne', hratio, mul_sub] using hscaled
  -- Rearranging the scaled inequality gives the scalar comparison.
  linarith

/-- For strictly positive observations `d` and competitor predictions `K g`, an exact fit
`K f = d` has a Poisson negative log-likelihood sum no larger than that of `g`. -/
theorem sum_poissonTerm_le_of_mulVec_eq
    {m n : ℕ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin m)}
    {f g : EuclideanSpace ℝ (Fin n)}
    (hdPos : ∀ i : Fin m, 0 < d i)
    (hg_forwardPos : ∀ i : Fin m, 0 < Matrix.mulVec K g i)
    (hfit : Matrix.mulVec K f = d) :
    (∑ i : Fin m,
        (Matrix.mulVec K f i - d i * Real.log (Matrix.mulVec K f i))) ≤
      ∑ i : Fin m,
        (Matrix.mulVec K g i - d i * Real.log (Matrix.mulVec K g i)) := by
  -- Compare the finite sum termwise after rewriting the fitted point to the data.
  refine Finset.sum_le_sum ?_
  intro i _
  have hfit_i : Matrix.mulVec K f i = d i :=
    congrArg (fun x : Fin m → ℝ ↦ x i) hfit
  simpa only [hfit_i] using poissonTerm_self_le (hdPos i) (hg_forwardPos i)

/-- An admissible point `f` with exact fit `K f = d` minimizes the Poisson negative
log-likelihood on the nonnegative feasible set with strictly positive forward data. -/
theorem isMinOn_negLogLikelihood_of_mulVec_eq
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hf_admissible : f ∈ admissibleSet K)
    (hfit : Matrix.mulVec K f = d) :
    IsMinOn
      (negLogLikelihood K d)
      (admissibleSet K)
      f := by
  rw [isMinOn_iff]
  intro g hg_admissible
  -- Extract the positivity side conditions from admissibility at both points.
  have hf_forwardPos : ∀ i : Fin m, 0 < Matrix.mulVec K f i :=
    forwardPos_of_mem_admissibleSet hf_admissible
  have hg_forwardPos : ∀ i : Fin m, 0 < Matrix.mulVec K g i :=
    forwardPos_of_mem_admissibleSet hg_admissible
  have hdPos : ∀ i : Fin m, 0 < d i := by
    intro i
    have hfit_i : Matrix.mulVec K f i = d i :=
      congrArg (fun x : Fin m → ℝ ↦ x i) hfit
    -- Transport positivity from the fitted forward data to the observation.
    simpa only [hfit_i] using hf_forwardPos i
  -- Normalize both objective values to the coordinate sum and compare termwise.
  rw [negLogLikelihood_def, negLogLikelihood_def]
  exact sum_poissonTerm_le_of_mulVec_eq hdPos hg_forwardPos hfit

end PoissonInverse
