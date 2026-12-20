/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Optimization.Algorithms.GradientDescent.ExactSequence
public import ReasLib.Optimization.LineSearch.Run
public import Mathlib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact line search for centered positive-definite quadratics

At a nonzero point, completing the square along the negative-gradient ray
gives the minimizing step size `(gᵀ g) / (gᵀ G g)` and the associated objective
decrease. At the origin the profile is constant, and the canonical rule chooses
zero. The closed-form rule defines a full exact gradient sequence and agrees
with the recorded step sizes in exact steepest-descent runs with strict decrease.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

open Matrix

namespace GradientDescent.Quadratic

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)

/-- Along the negative gradient at a nonzero point of a positive-definite centered quadratic,
the real line-search profile is a completed square centered at the exact step size. -/
theorem profile_eq_completedSquare
    (hG : G.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (β : ℝ) :
    let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G x
    let a : ℝ := dotProduct g g
    let c : ℝ := dotProduct g (G.mulVec g)
    GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x β =
      quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) +
        (c / 2) * (β - a / c) ^ (2 : ℕ) := by
  have hGsymm : G.IsSymm := hG.isSymm
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G x
  let a : ℝ := dotProduct g g
  let c : ℝ := dotProduct g (G.mulVec g)
  have hGrad : gradient (quadraticObjective G 0 0) x = g := by
    simpa [g] using gradient_quadraticObjective G 0 0 hGsymm x
  have hg_ne : g ≠ 0 := by
    -- The Hessian action is injective because a positive-definite matrix is invertible.
    intro hg0
    apply hx
    apply WithLp.ofLp_injective 2
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hG.isUnit)
    simpa only [g, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_zero, Matrix.mulVec_zero]
      using congrArg WithLp.ofLp hg0
  have hc_pos : 0 < c := by
    -- The quadratic coefficient of the ray profile is positive away from the stationary point.
    simpa [c, g] using hG.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg_ne)
  have hProfile :
      GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x β =
        quadraticObjective G 0 0 x - β * a + (β ^ (2 : ℕ) / 2 : ℝ) * c := by
    have hExpand :=
      quadraticObjective_eq_at_reference_add_gradient_displacement G 0 0 hGsymm x
        (-(β : ℝ) • g)
    have hLinear :
        dotProduct ((gradient (quadraticObjective G 0 0) x : EuclideanSpace ℝ (Fin n))) (-(β : ℝ) • g) = -β * a := by
      -- The linear term is `-β * gᵀ g`.
      rw [hGrad]
      rw [dotProduct_smul]
      simp [a]
    have hQuadratic :
        (1 / 2 : ℝ) * dotProduct (-(β : ℝ) • g) (G.mulVec (-(β : ℝ) • g)) =
          (β ^ (2 : ℕ) / 2 : ℝ) * c := by
      have hMul : G.mulVec (-(β : ℝ) • g) = -(β : ℝ) • G.mulVec g := by
        simpa using (Matrix.mulVec_smul G (-β) g.ofLp)
      -- The quadratic remainder is the positive coefficient `c / 2` times `β^2`.
      rw [hMul]
      simp [smul_dotProduct, dotProduct_smul, c]
      ring
    calc
      GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x β
          = quadraticObjective G 0 0 (x + (-(β : ℝ) • g)) := by
              rw [GradientDescent.lineSearchProfile, LineSearch.profile_apply, GradientDescent.direction, hGrad]
              simp [g]
      _ = quadraticObjective G 0 0 x +
            dotProduct ((gradient (quadraticObjective G 0 0) x : EuclideanSpace ℝ (Fin n))) (-(β : ℝ) • g) +
            (1 / 2 : ℝ) * dotProduct (-(β : ℝ) • g) (G.mulVec (-(β : ℝ) • g)) := hExpand
      _ = quadraticObjective G 0 0 x - β * a + (β ^ (2 : ℕ) / 2 : ℝ) * c := by
            rw [hLinear, hQuadratic]
            ring
  calc
    GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x β
        = quadraticObjective G 0 0 x - β * a + (β ^ (2 : ℕ) / 2 : ℝ) * c := hProfile
    _ = quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) + (c / 2) * (β - a / c) ^ (2 : ℕ) := by
          -- Completing the square exposes the unique minimizer of the one-dimensional profile.
          have hc_ne : c ≠ 0 := hc_pos.ne'
          field_simp [hc_ne]
          ring

/-- For a positive-definite centered quadratic at a nonzero point, taking the closed-form step
reduces the objective by a² / (2 c), where a = gᵀ g and c = gᵀ G g. -/
theorem objective_update_closedForm
    (hG : G.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G x
    let a : ℝ := dotProduct g g
    let c : ℝ := dotProduct g (G.mulVec g)
    let αcf := a / c
    quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) αcf x) =
      quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) := by
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G x
  let a : ℝ := dotProduct g g
  let c : ℝ := dotProduct g (G.mulVec g)
  let αcf : ℝ := a / c
  have hProfile :=
    profile_eq_completedSquare
      (G := G) hG hx αcf
  calc
    quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) αcf x)
        = GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x αcf := by
            -- The closed-form step is exactly the point on the steepest-descent ray at `αcf`.
            rw [GradientDescent.lineSearchProfile, LineSearch.profile_apply, GradientDescent.update_apply]
    _ = quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) +
          (c / 2) * (αcf - a / c) ^ (2 : ℕ) := by
            simpa [g, a, c, αcf] using hProfile
    _ = quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) := by
          -- At the center of the completed square, the quadratic remainder vanishes.
          simp [αcf]

/-- At zero the negative-gradient ray of a positive-definite centered quadratic is constant,
so step size zero minimizes its profile over nonnegative step sizes. -/
theorem zero_exactLineSearch
    (hG : G.PosDef) :
    IsExactLineSearchStepOnNonnegativeRay
      (quadraticObjective G (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ))
      0
      (GradientDescent.direction (quadraticObjective G (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ)) 0)
      0 := by
  have hGsymm : G.IsSymm := hG.isSymm
  have hGradZero :
      gradient (quadraticObjective G 0 0) 0 = 0 := by
    simpa using gradient_quadraticObjective G 0 0 hGsymm (0 : EuclideanSpace ℝ (Fin n))
  have hDirZero :
      GradientDescent.direction (quadraticObjective G 0 0) 0 = 0 := by
    simp [GradientDescent.direction, hGradZero]
  refine (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ⟨le_rfl, ?_⟩
  intro β hβ
  -- The centered quadratic has zero gradient at `0`, so the whole search ray collapses to `0`.
  simp [LineSearch.profile_apply, hDirZero]

/-- At a nonzero point of a positive-definite centered quadratic, the step size
(gᵀ g) / (gᵀ G g) minimizes the negative-gradient profile over nonnegative step sizes. -/
theorem closedForm_exactLineSearch
    (hG : G.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IsExactLineSearchStepOnNonnegativeRay
      (quadraticObjective G 0 0)
      x
      (GradientDescent.direction (quadraticObjective G 0 0) x)
      (dotProduct (G.mulVec x) (G.mulVec x) /
        dotProduct (G.mulVec x) (G.mulVec (G.mulVec x))) := by
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G x
  let a : ℝ := dotProduct g g
  let c : ℝ := dotProduct g (G.mulVec g)
  let αcf : ℝ := a / c
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hx
    apply WithLp.ofLp_injective 2
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hG.isUnit)
    simpa only [g, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_zero, Matrix.mulVec_zero]
      using congrArg WithLp.ofLp hg0
  have hc_pos : 0 < c := by
    -- Positive definiteness makes the quadratic coefficient of the ray strictly positive.
    simpa [c, g] using hG.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg_ne)
  have hnorm_sq : ‖g‖ ^ (2 : ℕ) = a := by
    simpa [g, a, dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq g)
  have ha_nonneg : 0 ≤ a := by
    nlinarith [sq_nonneg ‖g‖, hnorm_sq]
  have hαcf_nonneg : 0 ≤ αcf := by
    -- The closed-form step size is feasible because its numerator is a norm square.
    exact div_nonneg ha_nonneg hc_pos.le
  have hAtClosedForm :
      GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x αcf =
        quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) := by
    -- First rewrite the line-search value at `αcf` through the closed-form step formula.
    calc
      GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x αcf
          = quadraticObjective G 0 0 (GradientDescent.update (quadraticObjective G 0 0) αcf x) := by
              rw [GradientDescent.lineSearchProfile, LineSearch.profile_apply, GradientDescent.update_apply]
      _ = quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) := by
            simpa [g, a, c, αcf] using
              objective_update_closedForm
                (G := G) hG hx
  refine (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ?_
  refine ⟨?_, ?_⟩
  · simpa [g, a, c, αcf, Matrix.toLpLin_apply] using hαcf_nonneg
  · intro β hβ
    have hProfileβ :=
      profile_eq_completedSquare
        (G := G) hG hx β
    have hSquare_nonneg : 0 ≤ (β - a / c) ^ (2 : ℕ) := by
      positivity
    have hCorrection_nonneg : 0 ≤ (c / 2) * (β - a / c) ^ (2 : ℕ) := by
      nlinarith [hc_pos, hSquare_nonneg]
    -- The completed-square expansion shows every feasible `β` has value at least the center.
    calc
      GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x αcf
          = quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) := hAtClosedForm
      _ ≤ quadraticObjective G 0 0 x - a ^ (2 : ℕ) / (2 * c) +
            (c / 2) * (β - a / c) ^ (2 : ℕ) := by
              linarith
      _ = GradientDescent.lineSearchProfile (quadraticObjective G 0 0) x β := by
            simpa [g, a, c] using hProfileβ.symm

/-- In an exact line-search run on a positive-definite centered quadratic whose recorded
directions are the negative gradient, every iterate is nonzero. At zero the gradient vanishes,
which would contradict strict descent. -/
theorem run_iterate_ne_zero
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (A : LineSearch.Run (quadraticObjective G 0 0))
    (h_direction : ∀ k,
      A.d k = GradientDescent.direction (quadraticObjective G 0 0) (A.x k))
    (k : ℕ) : A.x k ≠ 0 := by
  intro hk
  have hGradZero : gradient (quadraticObjective G 0 0) (A.x k) = 0 := by
    rw [hk]
    simpa using gradient_quadraticObjective G 0 0 hG.isSymm (0 : EuclideanSpace ℝ (Fin n))
  have hStoredGradZero : A.g k = 0 := (A.gradient_eq k).symm.trans hGradZero
  have hDirZero : A.d k = 0 := by
    simp [h_direction k, GradientDescent.direction, hGradZero]
  have hDescent := A.descentDirection k
  simp [hStoredGradZero, hDirZero] at hDescent

/-- At a nonzero iterate of an exact line-search run on a positive-definite centered quadratic
with negative-gradient directions, the recorded step size equals (gᵀ g) / (gᵀ G g),
where g = G x is the gradient at that iterate. -/
theorem run_stepSize_eq_closedForm
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (A : LineSearch.Run (quadraticObjective G 0 0))
    (h_direction : ∀ k,
      A.d k = GradientDescent.direction (quadraticObjective G 0 0) (A.x k))
    {k : ℕ} (hk : A.x k ≠ 0) :
    A.α k =
      dotProduct (G.mulVec (A.x k)) (G.mulVec (A.x k)) /
        dotProduct (G.mulVec (A.x k)) (G.mulVec (G.mulVec (A.x k))) := by
  let g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin G (A.x k)
  let a : ℝ := dotProduct g g
  let c : ℝ := dotProduct g (G.mulVec g)
  let αcf : ℝ := a / c
  have hClosedForm : IsExactLineSearchStepOnNonnegativeRay
      (quadraticObjective G 0 0) (A.x k)
      (GradientDescent.direction (quadraticObjective G 0 0) (A.x k)) αcf :=
    closedForm_exactLineSearch (G := G) hG hk
  -- The recorded step is optimal against every nonnegative trial, including `αcf`.
  have hOptimal := (isMinOn_iff.mp (A.exactLineSearch k)) αcf hClosedForm.mem_Ici
  rw [h_direction k] at hOptimal
  change lineSearchProfile (quadraticObjective G 0 0) (A.x k) (A.α k) ≤
    lineSearchProfile (quadraticObjective G 0 0) (A.x k) αcf at hOptimal
  have hg_ne : g ≠ 0 := by
    -- Positive definiteness makes the Hessian action injective.
    intro hg_zero
    apply hk
    apply WithLp.ofLp_injective 2
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hG.isUnit)
    have hg_ofLp := congrArg WithLp.ofLp hg_zero
    change G.mulVec (A.x k).ofLp = (0 : Fin n → ℝ) at hg_ofLp
    simpa only [WithLp.ofLp_zero, Matrix.mulVec_zero] using hg_ofLp
  have hc_pos : 0 < c := by
    simpa [c, g] using hG.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg_ne)
  have hProfile (β : ℝ) :
      lineSearchProfile (quadraticObjective G 0 0) (A.x k) β =
        quadraticObjective G 0 0 (A.x k) - a ^ 2 / (2 * c) + (c / 2) * (β - αcf) ^ 2 :=
    profile_eq_completedSquare (G := G) hG hk β
  -- At the center the square vanishes. Optimality forces it to vanish at the recorded step too.
  rw [hProfile (A.α k), hProfile αcf] at hOptimal
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hOptimal
  have hCorrection : (c / 2) * (A.α k - αcf) ^ 2 ≤ 0 := by
    linarith only [hOptimal]
  have hSquare : (A.α k - αcf) ^ 2 = 0 := by
    have hNonpos := nonpos_of_mul_nonpos_right hCorrection (show 0 < c / 2 by positivity)
    exact le_antisymm hNonpos (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSquare)

/-- For an exact line-search run on a positive-definite centered quadratic with negative-gradient
directions, the recorded iterates and step sizes form an exact gradient descent sequence.
Each recorded step minimizes on the nonnegative ray and gives the corresponding affine update. -/
theorem run_isExactSequence
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (A : LineSearch.Run (quadraticObjective G 0 0))
    (h_direction : ∀ k,
      A.d k = GradientDescent.direction (quadraticObjective G 0 0) (A.x k)) :
    IsExactSequence (quadraticObjective G 0 0) A.x A.α := by
  intro k
  have hk := run_iterate_ne_zero hG A h_direction k
  refine ⟨?_, ?_⟩
  · rw [run_stepSize_eq_closedForm hG A h_direction hk]
    exact closedForm_exactLineSearch (G := G) hG hk
  · rw [GradientDescent.update_apply, ← h_direction k]
    exact A.update k

noncomputable section

/-- The exact step rule for a positive-definite centered quadratic is zero at the origin and
uses the quotient `(gᵀ g) / (gᵀ T g)` elsewhere, where `g = T y`. -/
@[expose] noncomputable def closedFormStepSize
    {T : Matrix (Fin n) (Fin n) ℝ} (hTpos : T.PosDef) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hy : y = 0 then
    0
  else
    dotProduct (T.mulVec y) (T.mulVec y) /
      dotProduct (T.mulVec y) (T.mulVec (T.mulVec y))

/-- Starting from `y0`, the canonical centered continuation
updates each iterate by one steepest-descent step with the closed-form step-size rule. -/
@[expose] noncomputable def closedFormIterates
    {T : Matrix (Fin n) (Fin n) ℝ} (hTpos : T.PosDef) (y0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => y0
  | k + 1 =>
      GradientDescent.update
        (quadraticObjective T 0 0)
        (closedFormStepSize hTpos
          (closedFormIterates hTpos y0 k))
        (closedFormIterates hTpos y0 k)

/-- The canonical centered continuation records at each
iterate the closed-form exact-line-search step size used by
`closedFormIterates`. -/
@[expose] noncomputable def closedFormSteps
    {T : Matrix (Fin n) (Fin n) ℝ} (hTpos : T.PosDef) (y0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  closedFormStepSize hTpos (closedFormIterates hTpos y0 k)

/-- The canonical centered continuation is a full
exact-line-search steepest-descent sequence for `quadraticObjective T 0 0`. -/
theorem closedForm_isExactSequence
    {T : Matrix (Fin n) (Fin n) ℝ} (hTpos : T.PosDef) (y0 : EuclideanSpace ℝ (Fin n)) :
    GradientDescent.IsExactSequence
      (quadraticObjective T 0 0)
      (closedFormIterates hTpos y0)
      (closedFormSteps hTpos y0) := by
  intro k
  by_cases hk : closedFormIterates hTpos y0 k = 0
  · -- At a stationary iterate, the canonical rule uses the zero exact line-search step.
    refine ⟨?_, rfl⟩
    simpa [closedFormSteps, closedFormStepSize, hk] using
      zero_exactLineSearch (G := T) hTpos
  · -- Otherwise the canonical rule uses the exact step given by the nonstationary quotient.
    refine ⟨?_, rfl⟩
    simpa [closedFormSteps, closedFormStepSize, hk] using
      closedForm_exactLineSearch (G := T) hTpos hk

/-- Any accepted exact steepest-descent step from `yk` is
no worse than the canonical closed-form first step, because both steps minimize the same
one-dimensional line-search objective on the nonnegative ray. -/
theorem firstStep_le_closedForm
    {T : Matrix (Fin n) (Fin n) ℝ} {yk yk1 : EuclideanSpace ℝ (Fin n)} {αk : ℝ}
    (hTpos : T.PosDef)
    (hStep :
      yk1 = GradientDescent.update (quadraticObjective T 0 0) αk yk)
    (hExactT :
      IsExactLineSearchStepOnNonnegativeRay
        (quadraticObjective T 0 0)
        yk
        (GradientDescent.direction (quadraticObjective T 0 0) yk)
        αk) :
    quadraticObjective T 0 0 yk1 ≤
      quadraticObjective T 0 0 (closedFormIterates hTpos yk 1) := by
  have hSeq := closedForm_isExactSequence hTpos yk
  have hOpt := hExactT.optimal (hSeq.exactLineSearch 0).nonneg
  have hInit : closedFormIterates hTpos yk 0 = yk := rfl
  rw [hStep, hSeq.update 0, hInit]
  simpa only [LineSearch.profile_apply, GradientDescent.update_apply] using hOpt

end

end GradientDescent.Quadratic
