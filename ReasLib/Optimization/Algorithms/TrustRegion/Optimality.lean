/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global optimality for the Euclidean trust-region subproblem

A feasible step globally minimizes the quadratic model on the radius ball
exactly when it admits a nonnegative multiplier satisfying shifted
stationarity and complementary slackness, with `B + λ I` positive
semidefinite. The quadratic difference identity proves sufficiency, and
the necessity proof derives the multiplier and curvature condition from
optimality on the ball.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- The shifted Hessian in the trust-region KKT condition is `B + λ I`. -/
def TrustRegionSubproblem.shiftedHessian
    (P : TrustRegionSubproblem n) (lambdaStar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.hessianApprox + lambdaStar • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- In the Euclidean step space, the matrix dot product
`x ⬝ᵥ x` is the squared norm `‖x‖₂²`. -/
private lemma dotProduct_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  -- Convert the coordinate dot product into the ambient inner product.
  have h := EuclideanSpace.inner_eq_star_dotProduct x x
  simpa [real_inner_self_eq_norm_sq] using h.symm

/-- Applying the shifted Hessian `B + λ I` to a vector
splits into the original Hessian action plus the radial term `λ s`. -/
lemma TrustRegionSubproblem.shiftedHessian_mulVec
    (P : TrustRegionSubproblem n) (lambdaStar : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    (P.shiftedHessian lambdaStar).mulVec s.ofLp =
      P.hessianApprox.mulVec s.ofLp + lambdaStar • s.ofLp := by
  -- Expand `B + λ I` on the test vector.
  rw [TrustRegionSubproblem.shiftedHessian, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- If `B sStar + g = -λ sStar`, the model difference from `sStar` to `s` is the
shifted-Hessian quadratic term plus `(λ / 2) * (‖sStar‖² - ‖s‖²)`. -/
lemma TrustRegionSubproblem.quadraticDifference_eq_shiftedHessian
    (P : TrustRegionSubproblem n) (sStar s : EuclideanSpace ℝ (Fin n)) (lambdaStar : ℝ)
    (hstat : P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -lambdaStar • sStar.ofLp) :
    P.quadraticModel s - P.quadraticModel sStar =
      (1 / 2 : ℝ) *
          dotProduct (s - sStar).ofLp ((P.shiftedHessian lambdaStar).mulVec (s - sStar).ofLp) +
        (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖s‖ ^ 2) := by
  -- Rewrite the model difference along the displacement `d = s - sStar`.
  let d : EuclideanSpace ℝ (Fin n) := s - sStar
  have hinc := P.quadraticModel_increment_eq sStar d 1
  have hnorm_gap :
      -lambdaStar * dotProduct sStar.ofLp d.ofLp - (lambdaStar / 2) * dotProduct d.ofLp d.ofLp =
        (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖s‖ ^ 2) := by
    -- Expand the squared norms of `s` and `sStar` in dot-product form.
    have hs : dotProduct s.ofLp s.ofLp = ‖s‖ ^ 2 :=
      dotProduct_self_eq_norm_sq s
    have hsStar : dotProduct sStar.ofLp sStar.ofLp = ‖sStar‖ ^ 2 :=
      dotProduct_self_eq_norm_sq sStar
    simp [d, dotProduct_sub, hs, hsStar, dotProduct_comm]
    ring
  have hsplit :
      -lambdaStar * dotProduct sStar.ofLp d.ofLp +
          (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) =
        (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) +
          (lambdaStar / 2) * dotProduct d.ofLp d.ofLp +
          (-lambdaStar * dotProduct sStar.ofLp d.ofLp - (lambdaStar / 2) * dotProduct d.ofLp d.ofLp) := by
    ring
  calc
    P.quadraticModel s - P.quadraticModel sStar
      = dotProduct P.gradient.ofLp d.ofLp +
          dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp) +
          (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
          have hstep : sStar + (1 : ℝ) • d = s := by simp [d]
          simpa only [hstep, one_mul, mul_one, one_pow] using hinc
    _ = dotProduct (-lambdaStar • sStar.ofLp) d.ofLp +
          (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
          have hdot :
              dotProduct P.gradient.ofLp d.ofLp + dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp) =
                dotProduct (-lambdaStar • sStar.ofLp) d.ofLp := by
            rw [dotProduct_comm P.gradient.ofLp d.ofLp, ← dotProduct_add]
            rw [add_comm P.gradient.ofLp, hstat, dotProduct_comm]
          rw [hdot]
    _ = -lambdaStar * dotProduct sStar.ofLp d.ofLp +
          (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
          simp [smul_dotProduct]
    _ = (1 / 2 : ℝ) * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) +
          (lambdaStar / 2) * dotProduct d.ofLp d.ofLp +
          (-lambdaStar * dotProduct sStar.ofLp d.ofLp - (lambdaStar / 2) * dotProduct d.ofLp d.ofLp) := by
          exact hsplit
    _ = (1 / 2 : ℝ) *
          dotProduct d.ofLp ((P.shiftedHessian lambdaStar).mulVec d.ofLp) +
        (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖s‖ ^ 2) := by
          rw [hnorm_gap, P.shiftedHessian_mulVec, dotProduct_add, dotProduct_smul]
          ring

/-- An interior feasible point remains feasible after a
small perturbation `t • d` whose size fits in the remaining trust-region radius gap. -/
private lemma TrustRegionSubproblem.add_smul_mem_feasibleSet_of_abs_mul_norm_le
    (P : TrustRegionSubproblem n) {sStar d : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (_hsStar : ‖sStar‖ < P.radius)
    (ht : |t| * ‖d‖ ≤ P.radius - ‖sStar‖) :
    sStar + t • d ∈ P.feasibleSet := by
  -- Bound the perturbed norm by the triangle inequality and absorb the explicit gap bound.
  rw [TrustRegionSubproblem.mem_feasibleSet_iff]
  have hnorm : ‖sStar + t • d‖ ≤ ‖sStar‖ + |t| * ‖d‖ := by
    simpa [norm_smul] using norm_add_le sStar (t • d)
  linarith

/-- A feasible step `sStar` minimizes the quadratic model on the trust-region ball if it has
a nonnegative multiplier satisfying shifted stationarity and complementarity, with a positive
semidefinite shifted Hessian. -/
lemma TrustRegionSubproblem.isSolution_of_exists_multiplier
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) {lambdaStar : ℝ}
    (hNonneg : 0 ≤ lambdaStar)
    (hStationarity : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp)
    (hFeasible : ‖sStar‖ ≤ P.radius)
    (hComplementarity : lambdaStar * (P.radius - ‖sStar‖) = 0)
    (hPosSemidef : (P.shiftedHessian lambdaStar).PosSemidef) :
    P.IsSolution sStar := by
  rw [TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn]
  refine ⟨?_, ?_⟩
  · -- Repackage the explicit norm bound as feasibility.
    simpa [TrustRegionSubproblem.mem_feasibleSet_iff] using hFeasible
  · rw [isMinOn_iff]
    intro s hs
    have hsFeasible : ‖s‖ ≤ P.radius :=
      (P.mem_feasibleSet_iff s).1 hs
    have hstatZero :
        P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp + lambdaStar • sStar.ofLp = 0 := by
      have htmp := hStationarity
      rw [P.shiftedHessian_mulVec] at htmp
      simpa [add_comm, add_left_comm, add_assoc] using
        congrArg (fun v ↦ v + P.gradient.ofLp) htmp
    have hstat :
        P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -lambdaStar • sStar.ofLp := by
      simpa [neg_smul] using eq_neg_iff_add_eq_zero.mpr hstatZero
    have hquad :
        0 ≤ (1 / 2 : ℝ) *
          dotProduct (s - sStar).ofLp ((P.shiftedHessian lambdaStar).mulVec (s - sStar).ofLp) := by
      -- Positive semidefiniteness controls the shifted quadratic term.
      have hnonneg :=
        Matrix.PosSemidef.dotProduct_mulVec_nonneg hPosSemidef (s - sStar).ofLp
      have hnonneg' :
          0 ≤ dotProduct (s - sStar).ofLp ((P.shiftedHessian lambdaStar).mulVec (s - sStar).ofLp) := by
        simpa using hnonneg
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by positivity
      exact mul_nonneg hhalf hnonneg'
    have hgap :
        0 ≤ (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖s‖ ^ 2) := by
      -- Complementarity reduces the norm-gap term to either `0` or the boundary gap.
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hComplementarity with hLambda | hBoundary
      · simp [hLambda]
      · have hsStar_eq : ‖sStar‖ = P.radius := by
          linarith
        have hradius_sq : 0 ≤ P.radius ^ 2 - ‖s‖ ^ 2 := by
          have hsub : 0 ≤ P.radius - ‖s‖ := sub_nonneg.mpr hsFeasible
          have hsum : 0 ≤ P.radius + ‖s‖ := by
            linarith [P.radius_pos, norm_nonneg s]
          have hmul : 0 ≤ (P.radius - ‖s‖) * (P.radius + ‖s‖) := mul_nonneg hsub hsum
          nlinarith
        have hscaled : 0 ≤ (lambdaStar / 2) * (P.radius ^ 2 - ‖s‖ ^ 2) := by
          have hhalf : 0 ≤ lambdaStar / 2 := by nlinarith
          exact mul_nonneg hhalf hradius_sq
        simpa [hsStar_eq] using hscaled
    have hdiff :=
      P.quadraticDifference_eq_shiftedHessian sStar s lambdaStar hstat
    have hdiff_nonneg : 0 ≤ P.quadraticModel s - P.quadraticModel sStar := by
      rw [hdiff]
      exact add_nonneg hquad hgap
    exact sub_nonneg.mp hdiff_nonneg

/-- An exact trust-region solution satisfies the first-order
residual inequality against every feasible comparison point on the ball. -/
private lemma TrustRegionSubproblem.linearizedNecessaryCondition_of_isSolution
    (P : TrustRegionSubproblem n) {sStar s : EuclideanSpace ℝ (Fin n)}
    (hsol : P.IsSolution sStar) (hs : s ∈ P.feasibleSet) :
    0 ≤ dotProduct (s - sStar).ofLp (P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp) := by
  rcases hsol with ⟨hsStar, hminOn⟩
  rw [isMinOn_iff] at hminOn
  let d : EuclideanSpace ℝ (Fin n) := s - sStar
  let a : ℝ := dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp)
  let b : ℝ := dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp)
  have hsStar_norm : ‖sStar‖ ≤ P.radius :=
    (P.mem_feasibleSet_iff sStar).mp hsStar
  have hs_norm : ‖s‖ ≤ P.radius :=
    (P.mem_feasibleSet_iff s).mp hs
  have hsegment_mem :
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → sStar + t • d ∈ P.feasibleSet := by
    intro t ht0 ht1
    -- Every segment point between two feasible steps stays in the closed trust-region ball.
    rw [P.mem_feasibleSet_iff]
    have hrewrite : sStar + t • d = (1 - t) • sStar + t • s := by
      dsimp only [d]
      rw [smul_sub, sub_smul, one_smul]
      abel
    calc
      ‖sStar + t • d‖ = ‖(1 - t) • sStar + t • s‖ := by rw [hrewrite]
      _ ≤ ‖(1 - t) • sStar‖ + ‖t • s‖ := norm_add_le _ _
      _ = (1 - t) * ‖sStar‖ + t * ‖s‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
              Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * P.radius + t * P.radius := by
            gcongr
      _ = P.radius := by ring
  have hincrement :
      ∀ t : ℝ,
        P.quadraticModel (sStar + t • d) - P.quadraticModel sStar = t * a + (1 / 2 : ℝ) * t ^ 2 * b := by
    intro t
    -- Expanding the quadratic model along the feasible segment isolates the linear residual `a`.
    calc
      P.quadraticModel (sStar + t • d) - P.quadraticModel sStar
        = t * dotProduct P.gradient.ofLp d.ofLp +
            t * dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp) +
            (1 / 2 : ℝ) * t ^ 2 * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
            simpa [d] using P.quadraticModel_increment_eq sStar d t
      _ = t * dotProduct d.ofLp (P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp) +
            (1 / 2 : ℝ) * t ^ 2 * dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp) := by
            rw [dotProduct_comm P.gradient.ofLp d.ofLp, dotProduct_add]
            ring
      _ = t * a + (1 / 2 : ℝ) * t ^ 2 * b := by simp [a, b]
  by_contra ha_nonneg
  have ha_neg : a < 0 := lt_of_not_ge ha_nonneg
  let t : ℝ := min 1 ((-a) / (2 * (|b| + 1)))
  have ht_pos : 0 < t := by
    -- Choosing `t` positive and small forces the negative linear term to dominate the quadratic term.
    have hdiv_pos : 0 < (-a) / (2 * (|b| + 1)) := by
      have hnum : 0 < -a := by linarith
      have hden : 0 < 2 * (|b| + 1) := by positivity
      exact div_pos hnum hden
    exact lt_min one_pos hdiv_pos
  have ht0 : 0 ≤ t := le_of_lt ht_pos
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact min_le_left _ _
  have hfeasible_t : sStar + t • d ∈ P.feasibleSet :=
    hsegment_mem ht0 ht1
  have hmodel_t : 0 ≤ P.quadraticModel (sStar + t • d) - P.quadraticModel sStar := by
    have hmin := hminOn (sStar + t • d) hfeasible_t
    linarith
  have hquadratic_nonneg : 0 ≤ t * a + (1 / 2 : ℝ) * t ^ 2 * b := by
    simpa [hincrement t] using hmodel_t
  have ht_small : t * (|b| + 1) ≤ -a / 2 := by
    have ht_le :
        t ≤ (-a) / (2 * (|b| + 1)) := by
      dsimp [t]
      exact min_le_right _ _
    have habs_nonneg : 0 ≤ |b| + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht_le habs_nonneg
    have hden_ne : 2 * (|b| + 1) ≠ 0 := by positivity
    calc
      t * (|b| + 1)
        ≤ ((-a) / (2 * (|b| + 1))) * (|b| + 1) := hmul
      _ = -a / 2 := by
            field_simp [hden_ne]
  have hquadratic_upper : (1 / 2 : ℝ) * t ^ 2 * b ≤ -t * a / 4 := by
    have hcoeff_nonneg : 0 ≤ (1 / 2 : ℝ) * t ^ 2 := by positivity
    calc
      (1 / 2 : ℝ) * t ^ 2 * b ≤ (1 / 2 : ℝ) * t ^ 2 * |b| := by
        exact mul_le_mul_of_nonneg_left (le_abs_self b) hcoeff_nonneg
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * (|b| + 1) := by
        have habs_le : |b| ≤ |b| + 1 := by
          linarith [abs_nonneg b]
        exact mul_le_mul_of_nonneg_left habs_le hcoeff_nonneg
      _ = ((1 / 2 : ℝ) * t) * (t * (|b| + 1)) := by ring
      _ ≤ ((1 / 2 : ℝ) * t) * (-a / 2) := by
        gcongr
      _ = -t * a / 4 := by ring
  have hnegative : t * a + (1 / 2 : ℝ) * t ^ 2 * b < 0 := by
    have hta_neg : t * a < 0 := mul_neg_of_pos_of_neg ht_pos ha_neg
    nlinarith
  linarith

/-- A vector whose linear form is minimized on the closed
trust-region ball at a boundary point must be a negative multiple of that boundary point. -/
private lemma TrustRegionSubproblem.boundaryResidual_eq_neg_smul
    (P : TrustRegionSubproblem n) {sStar r : EuclideanSpace ℝ (Fin n)}
    (hsBoundary : ‖sStar‖ = P.radius)
    (hr : r ≠ 0)
    (hlin : ∀ s : EuclideanSpace ℝ (Fin n), s ∈ P.feasibleSet → 0 ≤ dotProduct (s - sStar).ofLp r.ofLp) :
    ∃ lambdaStar : ℝ, 0 ≤ lambdaStar ∧ r = -lambdaStar • sStar := by
  let sCmp : EuclideanSpace ℝ (Fin n) := -((P.radius / ‖r‖) : ℝ) • r
  have hrNorm_ne : ‖r‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hr
  have hsStar_norm_ne : ‖sStar‖ ≠ 0 := by
    rw [hsBoundary]
    exact P.radius_pos.ne'
  have hsCmp_mem : sCmp ∈ P.feasibleSet := by
    -- The comparison point lies exactly on the trust-region boundary.
    rw [P.mem_feasibleSet_iff]
    have hsCmp_norm : ‖sCmp‖ = P.radius := by
      dsimp [sCmp]
      rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg P.radius_pos.le (norm_nonneg _))]
      field_simp [hrNorm_ne]
    rw [hsCmp_norm]
  have hcmp_ineq : 0 ≤ dotProduct (sCmp - sStar).ofLp r.ofLp :=
    hlin sCmp hsCmp_mem
  have hcmp_eval :
      dotProduct (sCmp - sStar).ofLp r.ofLp = -P.radius * ‖r‖ - dotProduct sStar.ofLp r.ofLp := by
    -- Expanding the comparison inequality isolates the boundary lower bound.
    dsimp [sCmp]
    rw [sub_dotProduct, smul_dotProduct]
    simp [dotProduct_self_eq_norm_sq]
    field_simp [hrNorm_ne]
  have hLower' : P.radius * ‖r‖ ≤ -dotProduct sStar.ofLp r.ofLp := by
    rw [hcmp_eval] at hcmp_ineq
    nlinarith
  have hLower : P.radius * ‖r‖ ≤ dotProduct sStar.ofLp (-r).ofLp := by
    simpa using hLower'
  have hUpper : dotProduct sStar.ofLp (-r).ofLp ≤ ‖sStar‖ * ‖-r‖ := by
    have hUpperInner : inner ℝ (-r) sStar ≤ ‖-r‖ * ‖sStar‖ :=
      real_inner_le_norm (-r) sStar
    have hInnerDot : inner ℝ (-r) sStar = dotProduct sStar.ofLp (-r).ofLp := by
      simpa using (EuclideanSpace.inner_eq_star_dotProduct (-r) sStar)
    rw [hInnerDot] at hUpperInner
    simpa [mul_comm] using hUpperInner
  have hEqDot : dotProduct sStar.ofLp (-r).ofLp = ‖sStar‖ * ‖-r‖ := by
    have hLowerNorm : ‖sStar‖ * ‖-r‖ ≤ dotProduct sStar.ofLp (-r).ofLp := by
      simpa [hsBoundary, norm_neg] using hLower
    nlinarith
  have hEqInner : inner ℝ (-r) sStar = ‖-r‖ * ‖sStar‖ := by
    have hInnerDot : inner ℝ (-r) sStar = dotProduct sStar.ofLp (-r).ofLp := by
      simpa using (EuclideanSpace.inner_eq_star_dotProduct (-r) sStar)
    rw [hInnerDot]
    simpa [mul_comm] using hEqDot
  have hCollinear : ‖sStar‖ • (-r) = ‖-r‖ • sStar :=
    (inner_eq_norm_mul_iff_real.mp hEqInner)
  refine ⟨‖r‖ / ‖sStar‖, div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  -- Divide the collinearity identity by `‖sStar‖` to solve for `r`.
  have hScaled : (-r) = (‖-r‖ / ‖sStar‖) • sStar := by
    calc
      (-r) = (1 / ‖sStar‖) • (‖sStar‖ • (-r)) := by
          simp [smul_smul, div_eq_mul_inv, hsStar_norm_ne]
      _ = (1 / ‖sStar‖) • (‖-r‖ • sStar) := by rw [hCollinear]
      _ = (‖-r‖ / ‖sStar‖) • sStar := by
          simp [smul_smul, div_eq_mul_inv, mul_comm]
  simpa [norm_neg] using congrArg Neg.neg hScaled

/-- If the linear form of a residual `r` is minimized at `sStar` on the closed trust-region
ball, then `r = -λ • sStar` for a nonnegative `λ` complementary to the radius gap. -/
lemma TrustRegionSubproblem.exists_multiplier_of_ballLinearMin
    (P : TrustRegionSubproblem n) {sStar r : EuclideanSpace ℝ (Fin n)}
    (hsFeasible : ‖sStar‖ ≤ P.radius)
    (hlin : ∀ s : EuclideanSpace ℝ (Fin n), s ∈ P.feasibleSet → 0 ≤ dotProduct (s - sStar).ofLp r.ofLp) :
    ∃ lambdaStar : ℝ,
      0 ≤ lambdaStar ∧
      r = -lambdaStar • sStar ∧
      lambdaStar * (P.radius - ‖sStar‖) = 0 := by
  by_cases hInterior : ‖sStar‖ < P.radius
  · -- In the interior, two-sided feasible perturbations force the residual to vanish.
    let ε : ℝ := (P.radius - ‖sStar‖) / (2 * (‖r‖ + 1))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      have hgap : 0 < P.radius - ‖sStar‖ := sub_pos.mpr hInterior
      positivity
    have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
    have hε_bound : |ε| * ‖r‖ ≤ P.radius - ‖sStar‖ := by
      rw [abs_of_nonneg hε_nonneg]
      have hr_le : ‖r‖ ≤ ‖r‖ + 1 := by
        nlinarith [norm_nonneg r]
      have hmul :
          ε * ‖r‖ ≤ ε * (‖r‖ + 1) := by
        exact mul_le_mul_of_nonneg_left hr_le hε_nonneg
      have hhalf :
          ε * (‖r‖ + 1) = (P.radius - ‖sStar‖) / 2 := by
        dsimp [ε]
        field_simp
      nlinarith [hmul]
    have hPlus_mem : sStar + ε • r ∈ P.feasibleSet :=
      P.add_smul_mem_feasibleSet_of_abs_mul_norm_le hInterior hε_bound
    have hMinus_mem : sStar + (-ε) • r ∈ P.feasibleSet := by
      apply P.add_smul_mem_feasibleSet_of_abs_mul_norm_le hInterior
      simpa [abs_neg] using hε_bound
    have hPlus : 0 ≤ ε * dotProduct r.ofLp r.ofLp := by
      simpa using hlin (sStar + ε • r) hPlus_mem
    have hMinus : 0 ≤ -ε * dotProduct r.ofLp r.ofLp := by
      simpa using hlin (sStar + (-ε) • r) hMinus_mem
    have hrr_nonneg := nonneg_of_mul_nonneg_right hPlus hε_pos
    have hrr_nonpos : dotProduct r.ofLp r.ofLp ≤ 0 := by
      have hprod : ε * dotProduct r.ofLp r.ofLp ≤ 0 := by simpa using hMinus
      exact nonpos_of_mul_nonpos_right hprod hε_pos
    have hrr_zero := le_antisymm hrr_nonpos hrr_nonneg
    have hr_zero : r = 0 := by
      have hnorm_zero : ‖r‖ = 0 := by
        have hnorm_sq := dotProduct_self_eq_norm_sq r
        rw [hrr_zero] at hnorm_sq
        exact (sq_eq_zero_iff).mp hnorm_sq.symm
      exact norm_eq_zero.mp hnorm_zero
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [hr_zero]
    · ring
  · -- On the boundary, the residual lies in the normal cone extracted by the comparison point.
    have hsBoundary : ‖sStar‖ = P.radius := by
      linarith
    by_cases hr : r = 0
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · simp [hr]
      · simp [hsBoundary]
    · rcases P.boundaryResidual_eq_neg_smul hsBoundary hr hlin with
        ⟨lambdaStar, hNonneg, hResidual⟩
      refine ⟨lambdaStar, hNonneg, hResidual, ?_⟩
      simp [hsBoundary]

/-- The quadratic forms of the opposite tilts
`z ± ε • sStar` add up with their mixed terms cancelled. -/
private lemma TrustRegionSubproblem.shiftedQuadratic_tiltSum_eq
    (P : TrustRegionSubproblem n) (lambdaStar : ℝ) (z sStar : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    dotProduct (z + ε • sStar).ofLp ((P.shiftedHessian lambdaStar).mulVec (z + ε • sStar).ofLp) +
      dotProduct (z - ε • sStar).ofLp ((P.shiftedHessian lambdaStar).mulVec (z - ε • sStar).ofLp) =
        2 * dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) +
          2 * ε ^ 2 * dotProduct sStar.ofLp ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp) := by
  -- Expanding both tilts once makes the cross terms cancel algebraically.
  simp [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    add_dotProduct, sub_dotProduct, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  ring

/-- With parameter `-2 ⟪z, sStar⟫ / ‖z‖²`, perturbing `sStar` along the nonorthogonal
direction `z` preserves its Euclidean norm. -/
private lemma boundaryPerturbation_preserves_norm
    {sStar z : EuclideanSpace ℝ (Fin n)} (hcross : dotProduct z.ofLp sStar.ofLp ≠ 0) :
    let t : ℝ := -2 * dotProduct z.ofLp sStar.ofLp / ‖z‖ ^ 2
    ‖sStar + t • z‖ = ‖sStar‖ := by
  dsimp
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hcross
    simp [hz]
  have hnormz_ne : ‖z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hz_ne
  have hnorm_sq :
      ‖sStar + (-2 * dotProduct z.ofLp sStar.ofLp / ‖z‖ ^ 2) • z‖ ^ 2 = ‖sStar‖ ^ 2 := by
    -- Expanding the squared norm shows that the chosen parameter cancels the cross term exactly.
    rw [← dotProduct_self_eq_norm_sq
        (sStar + (-2 * dotProduct z.ofLp sStar.ofLp / ‖z‖ ^ 2) • z),
      ← dotProduct_self_eq_norm_sq sStar]
    have hz_sq : dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 :=
      dotProduct_self_eq_norm_sq z
    simp [dotProduct_add, dotProduct_smul, dotProduct_comm, hz_sq]
    field_simp [pow_ne_zero 2 hnormz_ne]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

/-- Once the stationarity equation is normalized to
`B sStar + g = -λ sStar`, the exact boundary perturbation formula becomes a pure shifted-Hessian
quadratic term. -/
private lemma TrustRegionSubproblem.boundaryQuadraticDifference_eq
    (P : TrustRegionSubproblem n) (sStar z : EuclideanSpace ℝ (Fin n)) (lambdaStar t : ℝ)
    (hstat : P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -lambdaStar • sStar.ofLp)
    (hnorm : ‖sStar + t • z‖ = ‖sStar‖) :
    P.quadraticModel (sStar + t • z) - P.quadraticModel sStar =
      (1 / 2 : ℝ) * t ^ 2 * dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) := by
  have hdiff :=
    P.quadraticDifference_eq_shiftedHessian sStar (sStar + t • z) lambdaStar hstat
  have hnorm_sq : ‖sStar‖ ^ 2 - ‖sStar + t • z‖ ^ 2 = 0 := by
    nlinarith [congrArg (fun x : ℝ ↦ x ^ 2) hnorm]
  calc
    P.quadraticModel (sStar + t • z) - P.quadraticModel sStar
      = (1 / 2 : ℝ) *
          dotProduct ((sStar + t • z) - sStar).ofLp
            ((P.shiftedHessian lambdaStar).mulVec ((sStar + t • z) - sStar).ofLp) +
          (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖sStar + t • z‖ ^ 2) := by
            simpa using hdiff
    _ = (1 / 2 : ℝ) *
          dotProduct (t • z).ofLp ((P.shiftedHessian lambdaStar).mulVec (t • z).ofLp) +
          (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖sStar + t • z‖ ^ 2) := by
            simp [smul_dotProduct]
    _ = (1 / 2 : ℝ) *
          dotProduct (t • z).ofLp ((t : ℝ) • (P.shiftedHessian lambdaStar).mulVec z.ofLp) +
          (lambdaStar / 2) * (‖sStar‖ ^ 2 - ‖sStar + t • z‖ ^ 2) := by
            simp only [WithLp.ofLp_smul, Matrix.mulVec_smul]
    _ = (1 / 2 : ℝ) * t ^ 2 * dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) := by
            rw [hnorm_sq]
            simp [dotProduct_smul, smul_dotProduct]
            ring

/-- On the trust-region boundary, the exact sphere-preserving
perturbation in a nonorthogonal direction forces the shifted quadratic form to be nonnegative. -/
private lemma TrustRegionSubproblem.shiftedQuadratic_nonneg_of_boundary_nonorthogonal
    (P : TrustRegionSubproblem n) {sStar z : EuclideanSpace ℝ (Fin n)} {lambdaStar : ℝ}
    (hsol : P.IsSolution sStar)
    (hstat : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp)
    (hboundary : ‖sStar‖ = P.radius)
    (hcross : dotProduct z.ofLp sStar.ofLp ≠ 0) :
    0 ≤ dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) := by
  rcases hsol with ⟨_, hminOn⟩
  rw [isMinOn_iff] at hminOn
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hcross
    simp [hz]
  let t : ℝ := -2 * dotProduct z.ofLp sStar.ofLp / ‖z‖ ^ 2
  have hnorm : ‖sStar + t • z‖ = ‖sStar‖ := by
    simpa [t] using boundaryPerturbation_preserves_norm (sStar := sStar) (z := z) hcross
  have htrial : sStar + t • z ∈ P.feasibleSet := by
    -- The chosen perturbation lands exactly on the trust-region boundary.
    rw [P.mem_feasibleSet_iff, hnorm, hboundary]
  have hmodel : 0 ≤ P.quadraticModel (sStar + t • z) - P.quadraticModel sStar := by
    have hmin := hminOn (sStar + t • z) htrial
    linarith
  have hstat' := hstat
  rw [P.shiftedHessian_mulVec] at hstat'
  have hres :
      P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -lambdaStar • sStar.ofLp := by
    -- Rewrite stationarity once into the residual normal form used by the quadratic adapter.
    have hsum := congrArg (fun v ↦ v + P.gradient.ofLp) hstat'
    have hsum' :
        P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp + lambdaStar • sStar.ofLp = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using hsum
    simpa [neg_smul] using eq_neg_iff_add_eq_zero.mpr hsum'
  have hdiff :=
    P.boundaryQuadraticDifference_eq sStar z lambdaStar t hres hnorm
  have hprod :
      0 ≤ (1 / 2 : ℝ) * t ^ 2 * dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) := by
    simpa [hdiff] using hmodel
  have ht_ne_zero : t ≠ 0 := by
    -- Nonorthogonality makes the exact boundary parameter nonzero.
    dsimp [t]
    refine div_ne_zero ?_ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))
    exact mul_ne_zero (by norm_num) hcross
  have hfactor_pos : 0 < (1 / 2 : ℝ) * t ^ 2 := by
    have ht_sq : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne_zero
    nlinarith
  exact nonneg_of_mul_nonneg_right hprod hfactor_pos

/-- On the trust-region boundary, orthogonal directions are
handled by tilting them slightly into nonorthogonal directions and summing the resulting bounds. -/
private lemma TrustRegionSubproblem.shiftedQuadratic_nonneg_of_boundary_orthogonal
    (P : TrustRegionSubproblem n) {sStar z : EuclideanSpace ℝ (Fin n)} {lambdaStar : ℝ}
    (hsol : P.IsSolution sStar)
    (hstat : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp)
    (hboundary : ‖sStar‖ = P.radius)
    (horth : dotProduct z.ofLp sStar.ofLp = 0) :
    0 ≤ dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp) := by
  let qz : ℝ := dotProduct z.ofLp ((P.shiftedHessian lambdaStar).mulVec z.ofLp)
  let qs : ℝ := dotProduct sStar.ofLp ((P.shiftedHessian lambdaStar).mulVec sStar.ofLp)
  by_contra hqz_nonneg
  have hqz_neg : qz < 0 := lt_of_not_ge hqz_nonneg
  let ε : ℝ := min 1 ((-qz) / (4 * (|qs| + 1)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hdiv_pos : 0 < (-qz) / (4 * (|qs| + 1)) := by
      have hnum : 0 < -qz := by
        linarith
      have hden : 0 < 4 * (|qs| + 1) := by
        positivity
      exact div_pos hnum hden
    exact lt_min one_pos hdiv_pos
  have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hsStar_norm_ne : ‖sStar‖ ≠ 0 := by
    rw [hboundary]
    exact P.radius_pos.ne'
  have hPlus_cross : dotProduct (z + ε • sStar).ofLp sStar.ofLp ≠ 0 := by
    have hEval : dotProduct (z + ε • sStar).ofLp sStar.ofLp = ε * ‖sStar‖ ^ 2 := by
      simp [add_dotProduct, smul_dotProduct, horth, dotProduct_self_eq_norm_sq]
    rw [hEval]
    exact mul_ne_zero hε_ne (pow_ne_zero 2 hsStar_norm_ne)
  have hMinus_cross : dotProduct (z - ε • sStar).ofLp sStar.ofLp ≠ 0 := by
    have hEval : dotProduct (z - ε • sStar).ofLp sStar.ofLp = -(ε * ‖sStar‖ ^ 2) := by
      simp [sub_dotProduct, smul_dotProduct, horth, dotProduct_self_eq_norm_sq]
    rw [hEval]
    exact neg_ne_zero.mpr <| mul_ne_zero hε_ne (pow_ne_zero 2 hsStar_norm_ne)
  have hPlus_nonneg :
      0 ≤ dotProduct (z + ε • sStar).ofLp
        ((P.shiftedHessian lambdaStar).mulVec (z + ε • sStar).ofLp) :=
    P.shiftedQuadratic_nonneg_of_boundary_nonorthogonal hsol hstat hboundary hPlus_cross
  have hMinus_nonneg :
      0 ≤ dotProduct (z - ε • sStar).ofLp
        ((P.shiftedHessian lambdaStar).mulVec (z - ε • sStar).ofLp) :=
    P.shiftedQuadratic_nonneg_of_boundary_nonorthogonal hsol hstat hboundary hMinus_cross
  have hSum_nonneg :
      0 ≤ dotProduct (z + ε • sStar).ofLp
            ((P.shiftedHessian lambdaStar).mulVec (z + ε • sStar).ofLp) +
          dotProduct (z - ε • sStar).ofLp
            ((P.shiftedHessian lambdaStar).mulVec (z - ε • sStar).ofLp) := by
    exact add_nonneg hPlus_nonneg hMinus_nonneg
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    exact min_le_left _ _
  have hε_sq_le : ε ^ 2 ≤ ε := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hε_le_one hε_nonneg
  have hε_bound : ε * (|qs| + 1) ≤ -qz / 4 := by
    have hle : ε ≤ (-qz) / (4 * (|qs| + 1)) := by
      dsimp [ε]
      exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ |qs| + 1)
    have hden_ne : 4 * (|qs| + 1) ≠ 0 := by positivity
    calc
      ε * (|qs| + 1)
        ≤ ((-qz) / (4 * (|qs| + 1))) * (|qs| + 1) := hmul
      _ = -qz / 4 := by
            field_simp [hden_ne]
  have hTilt_small : 2 * ε ^ 2 * |qs| ≤ -qz / 2 := by
    calc
      2 * ε ^ 2 * |qs| ≤ 2 * ε ^ 2 * (|qs| + 1) := by
        nlinarith [abs_nonneg qs]
      _ ≤ 2 * ε * (|qs| + 1) := by
        have hsq_mul :
            ε ^ 2 * (|qs| + 1) ≤ ε * (|qs| + 1) := by
          exact mul_le_mul_of_nonneg_right hε_sq_le (by positivity : 0 ≤ |qs| + 1)
        nlinarith [hsq_mul]
      _ ≤ -qz / 2 := by
        nlinarith [hε_bound]
  have hQs_abs : 2 * ε ^ 2 * qs ≤ 2 * ε ^ 2 * |qs| := by
    exact mul_le_mul_of_nonneg_left (le_abs_self qs) (by positivity)
  have hSum_neg : 2 * qz + 2 * ε ^ 2 * qs < 0 := by
    nlinarith [hqz_neg, hTilt_small, hQs_abs]
  rw [P.shiftedQuadratic_tiltSum_eq] at hSum_nonneg
  have : 0 ≤ 2 * qz + 2 * ε ^ 2 * qs := by
    simpa [qz, qs] using hSum_nonneg
  linarith

/-- Once stationarity and complementarity are known, the
shifted Hessian `B + λ I` is positive semidefinite at a trust-region minimizer. -/
lemma TrustRegionSubproblem.shiftedHessian_posSemidef_of_isSolution
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) {lambdaStar : ℝ}
    (hsol : P.IsSolution sStar)
    (hstat : (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp)
    (hcompl : lambdaStar * (P.radius - ‖sStar‖) = 0) :
    (P.shiftedHessian lambdaStar).PosSemidef := by
  have hSymm : (P.shiftedHessian lambdaStar).IsSymm := by
    simpa [TrustRegionSubproblem.shiftedHessian] using
      P.hessianApprox_symm.add ((Matrix.isSymm_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsSymm).smul lambdaStar)
  have hHerm : (P.shiftedHessian lambdaStar).IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using hSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro z
  have hsFeasible : ‖sStar‖ ≤ P.radius :=
    (P.mem_feasibleSet_iff sStar).mp hsol.1
  let zP : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  have hzNonneg : 0 ≤ dotProduct zP.ofLp ((P.shiftedHessian lambdaStar).mulVec zP.ofLp) := by
    by_cases hInterior : ‖sStar‖ < P.radius
    · -- An interior minimizer is unconstrained, so `λ = 0` and small feasible perturbations work.
      have hLambdaZero : lambdaStar = 0 :=
        (mul_eq_zero.mp hcompl).resolve_right (sub_pos.mpr hInterior).ne'
      let ε : ℝ := (P.radius - ‖sStar‖) / (2 * (‖zP‖ + 1))
      have hε_pos : 0 < ε := by
        dsimp [ε]
        have hgap : 0 < P.radius - ‖sStar‖ := sub_pos.mpr hInterior
        positivity
      have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
      have hε_bound : |ε| * ‖zP‖ ≤ P.radius - ‖sStar‖ := by
        rw [abs_of_nonneg hε_nonneg]
        have hz_le : ‖zP‖ ≤ ‖zP‖ + 1 := by
          nlinarith [norm_nonneg zP]
        have hmul :
            ε * ‖zP‖ ≤ ε * (‖zP‖ + 1) := by
          exact mul_le_mul_of_nonneg_left hz_le hε_nonneg
        have hhalf :
            ε * (‖zP‖ + 1) = (P.radius - ‖sStar‖) / 2 := by
          dsimp [ε]
          field_simp
        nlinarith [hmul]
      have hTrial_mem : sStar + ε • zP ∈ P.feasibleSet :=
        P.add_smul_mem_feasibleSet_of_abs_mul_norm_le hInterior hε_bound
      rcases hsol with ⟨_, hminOn⟩
      rw [isMinOn_iff] at hminOn
      have hModel : 0 ≤ P.quadraticModel (sStar + ε • zP) - P.quadraticModel sStar := by
        have hmin := hminOn (sStar + ε • zP) hTrial_mem
        linarith
      have hStat_zero : P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -(0 : ℝ) • sStar.ofLp := by
        have hStat_zero' : (P.shiftedHessian 0).mulVec sStar.ofLp = -P.gradient.ofLp := by
          simpa [hLambdaZero] using hstat
        have hVec : P.hessianApprox.mulVec sStar.ofLp = -P.gradient.ofLp := by
          simpa [P.shiftedHessian_mulVec] using hStat_zero'
        simpa using eq_neg_iff_add_eq_zero.mp hVec
      have hDiff :=
        P.quadraticDifference_eq_shiftedHessian sStar (sStar + ε • zP) 0 hStat_zero
      have hQuad :
          0 ≤ ((1 / 2 : ℝ) * ε ^ 2) *
            dotProduct zP.ofLp ((P.shiftedHessian 0).mulVec zP.ofLp) := by
        rw [hDiff] at hModel
        simpa [dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, pow_two, mul_assoc]
          using hModel
      have hCoeff : 0 < (1 / 2 : ℝ) * ε ^ 2 := by positivity
      have hNonneg0 := nonneg_of_mul_nonneg_right hQuad hCoeff
      simpa [hLambdaZero] using hNonneg0
    · -- On the boundary, use the nonorthogonal and orthogonal quadratic lemmas.
      have hBoundary : ‖sStar‖ = P.radius := by
        linarith [hsFeasible]
      by_cases hCross : dotProduct zP.ofLp sStar.ofLp = 0
      · exact P.shiftedQuadratic_nonneg_of_boundary_orthogonal hsol hstat hBoundary hCross
      · exact P.shiftedQuadratic_nonneg_of_boundary_nonorthogonal hsol hstat hBoundary hCross
  simpa only [zP, WithLp.ofLp_toLp, star_trivial] using hzNonneg

/-- Every global minimizer on the trust-region ball admits a nonnegative multiplier
satisfying shifted stationarity, complementarity, and positive semidefiniteness. -/
lemma TrustRegionSubproblem.exists_multiplier_of_isSolution
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) (hsol : P.IsSolution sStar) :
    ∃ lambdaStar : ℝ,
      0 ≤ lambdaStar ∧
      (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
      ‖sStar‖ ≤ P.radius ∧
      lambdaStar * (P.radius - ‖sStar‖) = 0 ∧
      (P.shiftedHessian lambdaStar).PosSemidef := by
  -- Combine the linearized necessary condition with the closed-ball multiplier extraction, then
  -- normalize the residual once into stationarity and invoke the PSD helper.
  have hsFeasible : ‖sStar‖ ≤ P.radius :=
    (P.mem_feasibleSet_iff sStar).mp hsol.1
  let r : EuclideanSpace ℝ (Fin n) := Matrix.toLpLin 2 2 P.hessianApprox sStar + P.gradient
  have hlin :
      ∀ s : EuclideanSpace ℝ (Fin n), s ∈ P.feasibleSet → 0 ≤ dotProduct (s - sStar).ofLp r.ofLp := by
    intro s hs
    simpa [r, Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using
      P.linearizedNecessaryCondition_of_isSolution hsol hs
  rcases
      P.exists_multiplier_of_ballLinearMin (sStar := sStar)
        (r := r) hsFeasible hlin with
    ⟨lambdaStar, hNonneg, hResidual, hCompl⟩
  have hResidualPoint :
      Matrix.toLpLin 2 2 P.hessianApprox sStar + P.gradient = -(lambdaStar • sStar) := by
    simpa [r] using hResidual
  have hResidual' :
      P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp = -(lambdaStar • sStar.ofLp) := by
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp) hResidualPoint
  have hStationarityVec :
      P.hessianApprox.mulVec sStar.ofLp + lambdaStar • sStar.ofLp = -P.gradient.ofLp := by
    -- Reorder the residual equation once to isolate the shifted-Hessian stationarity term.
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      P.hessianApprox.mulVec sStar.ofLp + lambdaStar • sStar.ofLp + P.gradient.ofLp
        = P.hessianApprox.mulVec sStar.ofLp + P.gradient.ofLp + lambdaStar • sStar.ofLp := by
            abel
      _ = 0 := by
            simpa using (eq_neg_iff_add_eq_zero.mp hResidual')
  have hStationarity :
      (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp := by
    simpa [P.shiftedHessian_mulVec] using hStationarityVec
  refine ⟨lambdaStar, hNonneg, hStationarity, hsFeasible, hCompl, ?_⟩
  exact P.shiftedHessian_posSemidef_of_isSolution sStar hsol hStationarity hCompl

/-- A step solves the trust-region subproblem if and only if it is norm-feasible and admits
a nonnegative multiplier satisfying shifted stationarity, complementarity, and positive
semidefiniteness of the shifted Hessian. -/
theorem TrustRegionSubproblem.isSolution_iff_exists_multiplier
    (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSolution sStar ↔
      ∃ lambdaStar : ℝ,
        0 ≤ lambdaStar ∧
        (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
        ‖sStar‖ ≤ P.radius ∧
        lambdaStar * (P.radius - ‖sStar‖) = 0 ∧
        (P.shiftedHessian lambdaStar).PosSemidef := by
  constructor
  · -- The forward implication is isolated in a dedicated helper lemma.
    intro hsol
    exact P.exists_multiplier_of_isSolution sStar hsol
  · -- The reverse implication is the completed quadratic-model argument.
    rintro ⟨lambdaStar, hNonneg, hStationarity, hFeasible, hComplementarity, hPosSemidef⟩
    exact P.isSolution_of_exists_multiplier sStar hNonneg hStationarity hFeasible
      hComplementarity hPosSemidef
