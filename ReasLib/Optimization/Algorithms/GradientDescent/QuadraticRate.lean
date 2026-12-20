/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.CenteredQuadratic
public import ReasLib.Analysis.Matrix.EnergyNorm
import ReasLib.Analysis.Matrix.Kantorovich
public import ReasLib.Optimization.Algorithms.GradientDescent.QuadraticLineSearch
import Mathlib.Analysis.SpecificLimits.Normed
import ReasLib.Analysis.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact steepest descent on positive-definite quadratics

For a centered quadratic with a positive-definite matrix, exact line
search gives an objective contraction bounded by the square of
`(λmax - λmin) / (λmax + λmin)`. The proof compares with the
closed-form step and applies the Kantorovich inequality. The resulting
energy-norm bound is geometric, and norm comparison yields Euclidean
convergence to zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

open Matrix Filter

namespace GradientDescent.Quadratic

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
variable {lambdaMax lambdaMin : ℝ}

/-- An exact step from a nonzero point has objective value at most that of the closed-form trial
on the same negative-gradient ray. -/
private theorem exactStep_le_closedFormTrial
    (hG : G.PosDef) {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α) (k : ℕ) (hk : x k ≠ 0) :
    let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G (x k)
    let αcf : ℝ := dotProduct g g / dotProduct g (G.mulVec g)
    quadraticObjective G 0 0 (x (k + 1)) ≤
      quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) αcf (x k)) := by
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G (x k)
  let αcf : ℝ := dotProduct g g / dotProduct g (G.mulVec g)
  have hClosedForm :
      IsExactLineSearchStepOnNonnegativeRay
        (quadraticObjective G 0 0)
        (x k)
        (GradientDescent.direction (quadraticObjective G 0 0) (x k))
        αcf := by
    -- The closed-form step is itself exact on a nonstationary centered quadratic iterate.
    simpa [g, αcf] using closedForm_exactLineSearch (G := G) hG hk
  have hClosedForm_nonneg : 0 ≤ αcf := hClosedForm.nonneg
  have hOptimal :
      LineSearch.profile (quadraticObjective G 0 0) (x k) (GradientDescent.direction (quadraticObjective G 0 0) (x k)) (α k) ≤
        LineSearch.profile (quadraticObjective G 0 0) (x k) (GradientDescent.direction (quadraticObjective G 0 0) (x k)) αcf :=
    (hSeq.exactLineSearch k).optimal hClosedForm_nonneg
  calc
    quadraticObjective G 0 0 (x (k + 1))
        = quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) (α k) (x k)) := by
            -- The iterate update identifies the accepted next point with the algorithm step.
            simpa using congrArg (quadraticObjective G 0 0) (hSeq.update k)
    _ ≤ quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) αcf (x k)) := by
          -- Compare the accepted exact step against the closed-form exact step on the same ray.
          simpa [LineSearch.profile_apply, GradientDescent.update_apply] using hOptimal

/-- An exact gradient descent sequence for a positive-definite centered quadratic stays at zero
in the step after reaching it. -/
theorem succ_eq_zero
    (hG : G.PosDef)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    (k : ℕ) (hk : x k = 0) :
    x (k + 1) = 0 := by
  have hGsymm : G.IsSymm := hG.isSymm
  -- At the minimizer, the steepest-descent direction is `0`, so the update stays fixed.
  simpa [hk, GradientDescent.update_apply, GradientDescent.direction,
    gradient_quadraticObjective G 0 0 hGsymm (0 : EuclideanSpace ℝ (Fin n))] using hSeq.update k

/-- An exact step from a nonzero point of a positive-definite centered quadratic multiplies
the objective by at most the square of the ratio of the difference of the extreme
eigenvalues to their sum. -/
theorem objective_succ_le
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    (k : ℕ) (hk : x k ≠ 0) :
    quadraticObjective G 0 0 (x (k + 1)) ≤
      (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ (2 : ℕ)) *
        quadraticObjective G 0 0 (x k) := by
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G (x k)
  let a : ℝ := dotProduct g g
  let c : ℝ := dotProduct g (G.mulVec g)
  let d : ℝ := dotProduct g (G⁻¹.mulVec g)
  let q : ℝ := (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)
  have hStep :
      quadraticObjective G 0 0 (x (k + 1)) ≤
        quadraticObjective G 0 0 (x k) - a ^ (2 : ℕ) / (2 * c) := by
    calc
      quadraticObjective G 0 0 (x (k + 1))
          ≤ quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) (a / c) (x k)) := by
              -- Compare the accepted exact step against the closed-form exact step.
              simpa [g, a, c] using
                exactStep_le_closedFormTrial
                  (G := G) hG hSeq k hk
      _ = quadraticObjective G 0 0 (x k) - a ^ (2 : ℕ) / (2 * c) := by
            -- The completed-square profile gives the exact decrease.
            simpa [g, a, c] using
              objective_update_closedForm
                (G := G) hG hk
  have hg_ne : g ≠ 0 := by
    -- Invertibility of `G` identifies nonstationarity with a nonzero gradient ray.
    intro hg0
    apply hk
    apply WithLp.ofLp_injective 2
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hG.isUnit)
    simpa only [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Matrix.mulVec_zero]
      using congrArg WithLp.ofLp hg0
  have hc_pos : 0 < c := by
    -- The ray curvature is positive on every nonstationary centered quadratic iterate.
    simpa [c, g] using hG.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg_ne)
  have hd_pos : 0 < d := by
    -- The inverse quadratic form is positive for the same nonzero gradient ray.
    simpa [d, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hG.inv.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg_ne)
  have hObj :
      quadraticObjective G 0 0 (x k) = (1 / 2 : ℝ) * d := by
    -- Rewrite the current objective exactly as the inverse-gradient quadratic form.
    simpa [g, d, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      Matrix.CenteredQuadratic.objective_eq_half_inverse_gradient_form
        (G := G) hG (x k)
  have hK :
      ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) ≤
        a ^ (2 : ℕ) / (c * d) := by
    -- The Kantorovich quotient `(gᵀ g)^2 / ((gᵀ G g) (gᵀ G⁻¹ g))` has the sharp spectral lower bound.
    simpa [a, c, d, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_assoc, mul_left_comm, mul_comm] using
      Matrix.PosDef.kantorovichInequality_euclidean
        (G := G) (hG := hG) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
        hLambdaMax hLambdaMin (g := g) hg_ne
  obtain ⟨hLambdaMinPos, hLambdaMaxPos, _⟩ :=
    Matrix.PosDef.eigenvalue_endpoints_pos_le (G := G) hG hLambdaMax hLambdaMin
  have hq_sq :
      q ^ (2 : ℕ) =
        1 - ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) := by
    have hq_def : q = (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin) := rfl
    have hSum_ne : lambdaMax + lambdaMin ≠ 0 := by positivity
    rw [hq_def]
    field_simp [hSum_ne]
    ring
  have hOneMinus :
      1 - a ^ (2 : ℕ) / (c * d) ≤ q ^ (2 : ℕ) := by
    -- Subtract the sharp spectral lower bound from `1`.
    rw [hq_sq]
    nlinarith
  have hRewrite :
      quadraticObjective G 0 0 (x k) - a ^ (2 : ℕ) / (2 * c) =
        (1 - a ^ (2 : ℕ) / (c * d)) * quadraticObjective G 0 0 (x k) := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hd_ne : d ≠ 0 := hd_pos.ne'
    -- Factor the objective drop through the ratio `1 - (gᵀ g)^2 / ((gᵀ G g)(gᵀ G⁻¹ g))`.
    rw [hObj]
    field_simp [hc_ne, hd_ne]
  calc
    quadraticObjective G 0 0 (x (k + 1))
        ≤ quadraticObjective G 0 0 (x k) - a ^ (2 : ℕ) / (2 * c) := hStep
    _ = (1 - a ^ (2 : ℕ) / (c * d)) * quadraticObjective G 0 0 (x k) := hRewrite
    _ ≤ q ^ (2 : ℕ) * quadraticObjective G 0 0 (x k) := by
          -- Multiply the scalar bound `1 - ratio ≤ q^2` by the positive current objective.
          exact mul_le_mul_of_nonneg_right hOneMinus
            (by rw [hObj]; nlinarith [hd_pos])
    _ = (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ (2 : ℕ)) *
          quadraticObjective G 0 0 (x k) := by
          simp [q]

/-- At a nonzero iterate of exact gradient descent on a positive-definite centered quadratic,
the ratio of successive objective errors is at most
((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin))² for the extreme eigenvalues. -/
theorem objective_ratio_le
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    (k : ℕ) (hNonstationary : x k ≠ 0) :
    (quadraticObjective G 0 0 (x (k + 1)) - quadraticObjective G 0 0 0) / ((quadraticObjective G 0 0) (x k) - (quadraticObjective G 0 0) 0) ≤
      (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ 2) := by
  have hk_pos : 0 < (quadraticObjective G 0 0) (x k) :=
    Matrix.CenteredQuadratic.objective_pos (G := G) hG hNonstationary
  have hStep :=
    objective_succ_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin hSeq k hNonstationary
  have hRatio :
      (quadraticObjective G 0 0) (x (k + 1)) / (quadraticObjective G 0 0) (x k) ≤
        (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ (2 : ℕ)) := by
    -- Divide the one-step objective estimate by the positive current objective value.
    exact (div_le_iff₀ hk_pos).2 hStep
  have hZero : quadraticObjective G 0 0 0 = 0 := by
    simp [quadraticObjective_apply]
  -- The centered minimizer satisfies `(quadraticObjective G 0 0) 0 = 0`, so the error ratio is just the objective ratio.
  simpa [hZero, pow_two] using hRatio

/-- At a nonzero iterate of exact gradient descent on a positive-definite centered quadratic,
the ratio of successive ellipsoid norms is at most
(lambdaMax - lambdaMin) / (lambdaMax + lambdaMin) for the extreme eigenvalues. -/
theorem energy_ratio_le
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    (k : ℕ) (hNonstationary : x k ≠ 0) :
    ellipsoidNorm G (x (k + 1)) / ellipsoidNorm G (x k) ≤
      ((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) := by
  let q : ℝ := (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)
  let hNorm : IsVectorNorm (ellipsoidNorm G) := ellipsoidNorm_isVectorNorm G hG
  have ⟨hLambdaMinPos, hLambdaMaxPos, hLambdaOrder⟩ :=
    Matrix.PosDef.eigenvalue_endpoints_pos_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin
  have hq_nonneg : 0 ≤ q := by
    have hSum_pos : 0 < lambdaMax + lambdaMin := by
      nlinarith
    exact div_nonneg (sub_nonneg.mpr hLambdaOrder) hSum_pos.le
  have hk_norm_ne : ellipsoidNorm G (x k) ≠ 0 := by
    intro hk_zero
    apply hNonstationary
    exact WithLp.ofLp_injective 2 ((hNorm.eq_zero_iff (x k).ofLp).1 hk_zero)
  have hk_norm_pos : 0 < ellipsoidNorm G (x k) := by
    exact lt_of_le_of_ne (hNorm.nonneg _) (Ne.symm hk_norm_ne)
  have hStep :=
    objective_succ_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin hSeq k hNonstationary
  have hEnergySq :
      (ellipsoidNorm G (x (k + 1))) ^ (2 : ℕ) ≤
        q ^ (2 : ℕ) * (ellipsoidNorm G (x k)) ^ (2 : ℕ) := by
    -- Rewrite the centered objective as one half of the squared `G`-energy on both iterates.
    rw [Matrix.CenteredQuadratic.objective_eq_half_ellipsoidNorm_sq (G := G) hG (x (k + 1)),
      Matrix.CenteredQuadratic.objective_eq_half_ellipsoidNorm_sq (G := G) hG (x k)] at hStep
    nlinarith
  have hEnergyLe :
      ellipsoidNorm G (x (k + 1)) ≤ q * ellipsoidNorm G (x k) := by
    -- Extract the square-root contraction from the squared-energy inequality.
    refine (sq_le_sq₀ (hNorm.nonneg _) (mul_nonneg hq_nonneg (hNorm.nonneg _))).1 ?_
    simpa [q, pow_two, mul_assoc, mul_left_comm, mul_comm] using hEnergySq
  -- Divide by the positive denominator `‖x k‖_G`.
  have hRatio : ellipsoidNorm G (x (k + 1)) / ellipsoidNorm G (x k) ≤ q := by
    exact (div_le_iff₀ hk_norm_pos).2 hEnergyLe
  simpa [q] using hRatio

/-- At a nonzero iterate of exact gradient descent on a positive-definite centered quadratic,
the ratio of successive Euclidean norms is at most
sqrt (lambdaMax / lambdaMin) * ((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin))
for the extreme eigenvalues. -/
theorem euclidean_ratio_le
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    (k : ℕ) (hNonstationary : x k ≠ 0) :
    l2Norm (x (k + 1)).ofLp / l2Norm (x k).ofLp ≤
      Real.sqrt (lambdaMax / lambdaMin) *
        ((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) := by
  let q : ℝ := (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)
  let hEnergyNorm : IsVectorNorm (ellipsoidNorm G) := ellipsoidNorm_isVectorNorm G hG
  have ⟨hLambdaMinPos, hLambdaMaxPos, hLambdaOrder⟩ :=
    Matrix.PosDef.eigenvalue_endpoints_pos_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin
  have hq_nonneg : 0 ≤ q := by
    have hSum_pos : 0 < lambdaMax + lambdaMin := by
      nlinarith
    exact div_nonneg (sub_nonneg.mpr hLambdaOrder) hSum_pos.le
  have hsqrtMin_pos : 0 < Real.sqrt lambdaMin := by
    exact Real.sqrt_pos.mpr hLambdaMinPos
  have hk_norm_ne : l2Norm (x k).ofLp ≠ 0 := by
    intro hk_zero
    apply hNonstationary
    simpa using (l2Norm_isVectorNorm.eq_zero_iff (x k).ofLp).1 hk_zero
  have hk_norm_pos : 0 < l2Norm (x k).ofLp := by
    exact lt_of_le_of_ne (l2Norm_isVectorNorm.nonneg _) (Ne.symm hk_norm_ne)
  have hk_energy_ne : ellipsoidNorm G (x k) ≠ 0 := by
    intro hk_zero
    apply hNonstationary
    exact WithLp.ofLp_injective 2 ((hEnergyNorm.eq_zero_iff (x k).ofLp).1 hk_zero)
  have hk_energy_pos : 0 < ellipsoidNorm G (x k) := by
    exact lt_of_le_of_ne (hEnergyNorm.nonneg _) (Ne.symm hk_energy_ne)
  have hLowerNext :
      Real.sqrt lambdaMin * l2Norm (x (k + 1)).ofLp ≤ ellipsoidNorm G (x (k + 1)) := by
    -- The least spectral endpoint gives the lower Euclidean-to-`G` comparison.
    simpa using
      sqrt_lambdaMin_mul_vectorTwoNorm_le_matrixInducedVectorNorm
        G hG lambdaMin hLambdaMin (x (k + 1))
  have hUpperCurrent :
      ellipsoidNorm G (x k) ≤ Real.sqrt lambdaMax * l2Norm (x k).ofLp := by
    -- The greatest spectral endpoint gives the matching upper comparison.
    simpa using
      matrixInducedVectorNorm_le_sqrt_lambdaMax_mul_vectorTwoNorm
        G hG lambdaMax hLambdaMax (x k)
  have hEnergyStepRatio :=
    energy_ratio_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin hSeq k hNonstationary
  have hEnergyStep :
      ellipsoidNorm G (x (k + 1)) ≤ q * ellipsoidNorm G (x k) := by
    -- Convert the ratio estimate back into the one-step `G`-energy inequality.
    exact (div_le_iff₀ hk_energy_pos).1 (by simpa [q] using hEnergyStepRatio)
  have hStep :
      l2Norm (x (k + 1)).ofLp ≤
        (q * (Real.sqrt lambdaMax / Real.sqrt lambdaMin)) * l2Norm (x k).ofLp := by
    have hChain :
        Real.sqrt lambdaMin * l2Norm (x (k + 1)).ofLp ≤
          q * (Real.sqrt lambdaMax * l2Norm (x k).ofLp) := by
      -- Sandwich the `G`-energy contraction between the two spectral norm comparisons.
      calc
        Real.sqrt lambdaMin * l2Norm (x (k + 1)).ofLp ≤ ellipsoidNorm G (x (k + 1)) := hLowerNext
        _ ≤ q * ellipsoidNorm G (x k) := hEnergyStep
        _ ≤ q * (Real.sqrt lambdaMax * l2Norm (x k).ofLp) := by
              exact mul_le_mul_of_nonneg_left hUpperCurrent hq_nonneg
    have hsqrtMin_ne : Real.sqrt lambdaMin ≠ 0 := hsqrtMin_pos.ne'
    have hRewrite :
        (q * (Real.sqrt lambdaMax / Real.sqrt lambdaMin)) * l2Norm (x k).ofLp =
          (q * (Real.sqrt lambdaMax * l2Norm (x k).ofLp)) / Real.sqrt lambdaMin := by
      field_simp [hsqrtMin_ne]
    rw [hRewrite]
    -- Divide by the positive factor `sqrt lambdaMin`.
    exact (le_div_iff₀ hsqrtMin_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hChain)
  have hRatio :
      l2Norm (x (k + 1)).ofLp / l2Norm (x k).ofLp ≤
        q * (Real.sqrt lambdaMax / Real.sqrt lambdaMin) := by
    -- Divide by the positive Euclidean norm of the current nonstationary iterate.
    exact (div_le_iff₀ hk_norm_pos).2 hStep
  have hSqrtDiv :
      Real.sqrt (lambdaMax / lambdaMin) = Real.sqrt lambdaMax / Real.sqrt lambdaMin := by
    rw [Real.sqrt_div hLambdaMaxPos.le lambdaMin]
  simpa [q, hSqrtDiv, mul_assoc, mul_left_comm, mul_comm] using hRatio

/-- Along an exact gradient descent sequence for a positive-definite centered quadratic, the
ellipsoid norm at index k is bounded by the initial norm times the kth power of
(lambdaMax - lambdaMin) / (lambdaMax + lambdaMin) for the extreme eigenvalues. -/
theorem energy_le_geometric
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α)
    : ∀ k : ℕ,
        ellipsoidNorm G (x k) ≤
          (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ k) *
            ellipsoidNorm G (x 0) := by
  let q : ℝ := (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)
  have ⟨hLambdaMinPos, hLambdaMaxPos, hLambdaOrder⟩ :=
    Matrix.PosDef.eigenvalue_endpoints_pos_le
      (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
      hG hLambdaMax hLambdaMin
  have hq_nonneg : 0 ≤ q := by
    have hSum_pos : 0 < lambdaMax + lambdaMin := by
      nlinarith
    exact div_nonneg (sub_nonneg.mpr hLambdaOrder) hSum_pos.le
  intro k
  induction k with
  | zero =>
      simp
  | succ k hk =>
      by_cases hZero : x k = 0
      · have hk_succ_zero :=
          succ_eq_zero
            (G := G) hG hSeq k hZero
        -- Once the sequence reaches `0`, every later `G`-energy is also `0`.
        have hZeroEnergy : ellipsoidNorm G ((0 : EuclideanSpace ℝ (Fin n)).ofLp) = 0 := by
          simp [ellipsoidNorm_eq_sqrt_dotProduct_mulVec]
        rw [hk_succ_zero, hZeroEnergy]
        exact mul_nonneg (pow_nonneg hq_nonneg _) ((ellipsoidNorm_isVectorNorm G hG).nonneg _)
      · let hEnergyNorm : IsVectorNorm (ellipsoidNorm G) := ellipsoidNorm_isVectorNorm G hG
        have hk_norm_ne : ellipsoidNorm G (x k) ≠ 0 := by
          intro hk_zero
          apply hZero
          simpa using (hEnergyNorm.eq_zero_iff (x k)).1 hk_zero
        have hk_norm_pos : 0 < ellipsoidNorm G (x k) := by
          exact lt_of_le_of_ne (hEnergyNorm.nonneg _) (Ne.symm hk_norm_ne)
        have hStep :
            ellipsoidNorm G (x (k + 1)) ≤ q * ellipsoidNorm G (x k) := by
          have hRatio :=
            energy_ratio_le
              (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
              hG hLambdaMax hLambdaMin hSeq k hZero
          exact (div_le_iff₀ hk_norm_pos).1 (by simpa [q] using hRatio)
        -- Combine the one-step contraction with the induction hypothesis.
        calc
          ellipsoidNorm G (x (k + 1)) ≤ q * ellipsoidNorm G (x k) := hStep
          _ ≤ q * (q ^ k * ellipsoidNorm G (x 0)) := by
                exact mul_le_mul_of_nonneg_left hk hq_nonneg
          _ = q ^ (k + 1) * ellipsoidNorm G (x 0) := by
                rw [pow_succ']
                ring
          _ = (((lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)) ^ (k + 1)) *
                ellipsoidNorm G (x 0) := by
                  simp [q]

/-- Exact gradient descent iterates for a positive-definite centered quadratic converge to the
minimizer at zero. -/
theorem tendsto_zero
    (hG : G.PosDef)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ)
    (hSeq : GradientDescent.IsExactSequence (quadraticObjective G 0 0) x α) :
    Tendsto x atTop (nhds 0) := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hEmpty | hNonempty
  · have hxZero : x = fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)) := by
      funext k
      ext i
      exact (hEmpty.false i).elim
    -- In the zero-dimensional case, every iterate is forced to be the minimizer `0`.
    simpa [hxZero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin n))) atTop (nhds 0))
  · obtain ⟨lambdaMax, lambdaMin, hLambdaMax, hLambdaMin⟩ :=
      Matrix.PosDef.exists_eigenvalue_endpoints (G := G) hG hNonempty
    let q : ℝ := (lambdaMax - lambdaMin) / (lambdaMax + lambdaMin)
    have ⟨hLambdaMinPos, hLambdaMaxPos, hLambdaOrder⟩ :=
      Matrix.PosDef.eigenvalue_endpoints_pos_le
        (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
        hG hLambdaMax hLambdaMin
    have hq_nonneg : 0 ≤ q := by
      have hSum_pos : 0 < lambdaMax + lambdaMin := by
        nlinarith
      exact div_nonneg (sub_nonneg.mpr hLambdaOrder) hSum_pos.le
    have hq_lt_one : q < 1 := by
      have hSum_pos : 0 < lambdaMax + lambdaMin := by
        nlinarith
      exact (div_lt_iff₀ hSum_pos).2 (by nlinarith)
    have hsqrtMin_pos : 0 < Real.sqrt lambdaMin := by
      exact Real.sqrt_pos.mpr hLambdaMinPos
    have hEnergyGeom :=
      energy_le_geometric
        (G := G) (lambdaMax := lambdaMax) (lambdaMin := lambdaMin)
        (x := x) (α := α) hG hLambdaMax hLambdaMin hSeq
    have hNormBound :
        ∀ k : ℕ,
          l2Norm (x k).ofLp ≤ q ^ k * ((Real.sqrt lambdaMin)⁻¹ * ellipsoidNorm G (x 0)) := by
      intro k
      have hLower :
          Real.sqrt lambdaMin * l2Norm (x k).ofLp ≤ ellipsoidNorm G (x k) := by
        -- The least spectral endpoint converts `G`-energy into a Euclidean lower bound.
        simpa using
          sqrt_lambdaMin_mul_vectorTwoNorm_le_matrixInducedVectorNorm
            G hG lambdaMin hLambdaMin (x k)
      have hScaled :
          l2Norm (x k).ofLp ≤ ellipsoidNorm G (x k) / Real.sqrt lambdaMin := by
        -- Divide the lower bound by the positive factor `sqrt lambdaMin`.
        exact (le_div_iff₀ hsqrtMin_pos).2 (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hLower)
      calc
        l2Norm (x k).ofLp ≤ ellipsoidNorm G (x k) / Real.sqrt lambdaMin := hScaled
        _ ≤ (q ^ k * ellipsoidNorm G (x 0)) / Real.sqrt lambdaMin := by
              exact div_le_div_of_nonneg_right (hEnergyGeom k) hsqrtMin_pos.le
        _ = q ^ k * ((Real.sqrt lambdaMin)⁻¹ * ellipsoidNorm G (x 0)) := by
              rw [div_eq_mul_inv]
              ring
    have hMajorantTendsto :
        Tendsto
          (fun k : ℕ ↦ q ^ k * ((Real.sqrt lambdaMin)⁻¹ * ellipsoidNorm G (x 0)))
          atTop (nhds 0) := by
      -- The geometric majorant tends to zero because `0 ≤ q < 1`.
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
          ((Real.sqrt lambdaMin)⁻¹ * ellipsoidNorm G (x 0))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Squeeze the ambient norm by the geometric majorant obtained from the `G`-energy decay.
    refine squeeze_zero_norm ?_ hMajorantTendsto
    intro k
    rw [sub_zero, Real.norm_of_nonneg (norm_nonneg (x k))]
    simpa [EuclideanSpace.norm_eq, l2Norm_eq_sqrt_sum_sq] using hNormBound k

/-- The Kantorovich contraction factor `((lambda1 - lambdaN)^2) / ((lambda1 + lambdaN)^2)`. -/
@[expose] noncomputable def contractionFactor (lambda1 lambdaN : ℝ) : ℝ :=
  (lambda1 - lambdaN) ^ (2 : ℕ) / (lambda1 + lambdaN) ^ (2 : ℕ)

/-- An exact negative-gradient step from a nonzero point of a positive-definite centered
quadratic contracts the objective by the Kantorovich factor of its extreme eigenvalues. -/
theorem objective_step_le
    {T : Matrix (Fin n) (Fin n) ℝ} {yk yk1 : EuclideanSpace ℝ (Fin n)} {αk lambda1 lambdaN : ℝ}
    (hTpos : T.PosDef)
    (hStep :
      yk1 = GradientDescent.update (quadraticObjective T 0 0) αk yk)
    (hExactT :
      IsExactLineSearchStepOnNonnegativeRay
        (quadraticObjective T 0 0)
        yk
        (GradientDescent.direction (quadraticObjective T 0 0) yk)
        αk)
    (hyk : yk ≠ 0)
    (hLambdaMax : IsGreatest (Set.range (hTpos.isHermitian.eigenvalues)) lambda1)
    (hLambdaMin : IsLeast (Set.range (hTpos.isHermitian.eigenvalues)) lambdaN)
    (hlambdaN_pos : 0 < lambdaN) :
    quadraticObjective T 0 0 yk1 ≤
      contractionFactor lambda1 lambdaN * quadraticObjective T 0 0 yk := by
  have hSeq := closedForm_isExactSequence hTpos yk
  have hRate := objective_succ_le T hTpos hLambdaMax hLambdaMin hSeq 0 hyk
  exact (firstStep_le_closedForm hTpos hStep hExactT).trans (by
    simpa only [closedFormIterates, contractionFactor, div_pow] using hRate)

end GradientDescent.Quadratic
