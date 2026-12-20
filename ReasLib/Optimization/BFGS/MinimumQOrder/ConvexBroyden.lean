/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.BFGS.MinimumQOrder
public import ReasLib.Optimization.Broyden.Trajectory
import ReasLib.Optimization.Broyden.ExactSearch
import ReasLib.Optimization.LineSearch.ExactRay
import ReasLib.Optimization.LineSearch.StationaryPoint
import ReasLib.Analysis.Calculus.Gradient.LineDeriv
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Convex.GradientMonotonicity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The order-one example for the convex Broyden class

Every parameter sequence in `[0, 1]` admits an exact-line-search
convex Broyden trajectory with identity initial Hessian approximation
along the points of the order-one BFGS example. Every such trajectory
with the same starting point follows the same iterates. These iterates
converge Q-superlinearly to the origin without reaching it in finitely
many steps and have Q-order exactly one.

## References

* Benqi Liu, Chenyi Li, and Zaiwen Wen, *The Minimum Q-Order of BFGS with Exact
  Line Search Is One* (2026), arXiv:2609.00596.
-/

public section

namespace BFGS.IsOrderOneExample

variable {n : ℕ} {ε R : ℝ}
variable {F : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
variable {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
variable {α : ℕ → ℝ}

/-- A differentiable objective restricted to an affine ray has derivative given by
pairing its gradient with the ray direction. -/
private theorem hasDerivAt_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} (hF : Differentiable ℝ F) (z d : E) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ F (z + a • d))
      (inner ℝ (gradient F (z + t • d)) d) t := by
  have h := DifferentiableAt.hasDerivAt_line_inner_gradient F (z + t • d) d
    hF.differentiableAt
  have hAt : HasDerivAt (fun a : ℝ ↦ F ((z + t • d) + a • d))
      (inner ℝ (gradient F (z + t • d)) d) (t + -t) := by
    simpa only [add_neg_cancel] using h
  have hShift := HasDerivAt.comp_add_const t (-t) hAt
  have hLine : (fun a : ℝ ↦ F ((z + t • d) + (a + -t) • d)) =
      fun a : ℝ ↦ F (z + a • d) := by
    funext a
    congr 1
    rw [add_smul, neg_smul]
    abel
  rwa [hLine] at hShift

/-- A differentiable convex objective with zero gradient is globally minimized at that
point. -/
private theorem isMinOn_univ_of_gradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} (hF : Differentiable ℝ F) (hconvex : ConvexOn ℝ Set.univ F)
    {z : E} (hz : gradient F z = 0) : IsMinOn F Set.univ z := by
  refine isMinOn_iff.mpr ?_
  intro w hw
  have hsupport := hconvex.firstOrder_of_hasFDerivAt
    (hF.differentiableAt (x := z)).hasFDerivAt (Set.mem_univ z) hw
  simpa only [← inner_gradient_left, hz, inner_zero_left, add_zero] using hsupport

/-- Every step of a nonterminating exact-search BFGS trajectory has positive length,
the secant equation before updating, exact-search orthogonality, and positive curvature. -/
private theorem bfgsStepGeometry
    (h : BFGS.IsOrderOneExample ε R F x₀ x B α) (k : ℕ) :
    0 < α k ∧
      BFGS.searchDirection (B k) (gradient F (x k)) ≠ 0 ∧
      x (k + 1) - x k =
        α k • BFGS.searchDirection (B k) (gradient F (x k)) ∧
      Matrix.mulVec (B k) (x (k + 1) - x k).ofLp =
        -(α k • gradient F (x k)).ofLp ∧
      inner ℝ (gradient F (x (k + 1))) (x (k + 1) - x k) = 0 ∧
      0 < dotProduct (x (k + 1) - x k).ofLp
        (gradient F (x (k + 1)) - gradient F (x k)).ofLp := by
  -- Read the BFGS recurrence and exact-search law from the bundled trajectory.
  have hRun := (BFGS.isTrajectory_iff F 1 x B α).mp h.trajectory
  have hF : Differentiable ℝ F := hRun.2.1
  obtain ⟨m, hm, hStrong⟩ := h.strongConvex
  have hStrict : StrictConvexOn ℝ Set.univ F := hStrong.strictConvexOn hm
  have hConvex : ConvexOn ℝ Set.univ F := hStrict.convexOn
  let g : EuclideanSpace ℝ (Fin n) := gradient F (x k)
  let d : EuclideanSpace ℝ (Fin n) := BFGS.searchDirection (B k) g
  let s : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
  have hg : g ≠ 0 := by
    intro hgZero
    have hMin : IsMinOn F Set.univ (x k) :=
      isMinOn_univ_of_gradient_eq_zero hF hConvex hgZero
    have hxZero : x k = 0 := (h.uniqueMinimizer (x k)).mp hMin
    exact h.nonterminating k hxZero
  have hBpos : (B k).PosDef := hRun.2.2.1 k
  have hDirectionSpec := BFGS.searchDirection_spec hBpos g
  have hDirectionSpec' : Matrix.mulVec (B k) d.ofLp = -g.ofLp := by
    simpa only [d, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
      hDirectionSpec
  have hd : d ≠ 0 := by
    intro hdZero
    have hdOf : d.ofLp = 0 := by
      simpa only [WithLp.ofLp_zero] using congrArg WithLp.ofLp hdZero
    rw [hdOf, Matrix.mulVec_zero] at hDirectionSpec'
    have hgOf : g.ofLp = 0 := neg_eq_zero.mp hDirectionSpec'.symm
    apply hg
    apply WithLp.ofLp_injective 2
    simpa only [WithLp.ofLp_zero] using hgOf
  have hDescent : inner ℝ g d < 0 := by
    have hPositive := BFGS.quadraticDenominator_pos hBpos hd
    have hPair : dotProduct d.ofLp (Matrix.mulVec (B k) d.ofLp) =
        -inner ℝ g d := by
      rw [hDirectionSpec']
      simp only [dotProduct_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    linarith
  have hExact := hRun.2.2.2.1 k
  have hExactData := (LineSearch.isExact_iff F (x k) d (α k)).mp hExact
  have hα : 0 < α k := by
    refine lt_of_le_of_ne hExactData.1 ?_
    intro hαZero
    have hαEq : α k = 0 := hαZero.symm
    have hDerivative := hasDerivAt_line hF (x k) d 0
    have hCone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      simp only [zero_add]
      rw [segment_eq_Icc zero_le_one]
      exact Set.Icc_subset_Ici_self
    have hMinZero : IsMinOn (fun t : ℝ ↦ F (x k + t • d)) (Set.Ici 0) 0 := by
      simpa only [hαEq] using hExactData.2
    have hNonnegative := hMinZero.isLocalMinOn.hasFDerivWithinAt_nonneg
      hDerivative.hasFDerivAt.hasFDerivWithinAt hCone
    have hNonnegative' : 0 ≤ inner ℝ g d := by
      simpa only [g, zero_smul, add_zero, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hNonnegative
    exact (not_lt_of_ge hNonnegative' hDescent)
  have hs : s = α k • d := by
    dsimp only [s, d]
    rw [hRun.2.2.2.2.1 k]
    abel
  have hBs : Matrix.mulVec (B k) s.ofLp = -(α k • g).ofLp := by
    rw [hs]
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, hDirectionSpec', smul_neg]
  have hStationaryDirection : inner ℝ (gradient F (x (k + 1))) d = 0 := by
    have hDerivative := hasDerivAt_line hF (x k) d (α k)
    rw [← hRun.2.2.2.2.1 k] at hDerivative
    have hLocal := hExactData.2.isLocalMin (Ici_mem_nhds hα)
    exact hLocal.hasDerivAt_eq_zero hDerivative
  have hOrthogonal : inner ℝ (gradient F (x (k + 1))) s = 0 := by
    rw [hs, inner_smul_right, hStationaryDirection, mul_zero]
  have hxDistinct : x k ≠ x (k + 1) := by
    intro hx
    have hsZero : s = 0 := sub_eq_zero.mpr hx.symm
    rw [hs, smul_eq_zero] at hsZero
    exact hd (hsZero.resolve_left hα.ne')
  have hCurvature : 0 < inner ℝ
      (gradient F (x (k + 1)) - gradient F (x k)) s := by
    exact (strictConvexOn_iff_inner_gradient_sub_pos F convex_univ
      (fun _ _ ↦ hF.differentiableAt)).mp hStrict
      (Set.mem_univ (x (k + 1))) (Set.mem_univ (x k)) hxDistinct.symm
  refine ⟨hα, hd, hs, hBs, hOrthogonal, ?_⟩
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hCurvature

/-- Adding a nonnegative self outer product to a positive-definite real matrix
preserves positive definiteness. -/
private theorem posDef_add_gradientRankOne
    {ι : Type*} [Finite ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (g : EuclideanSpace ℝ ι)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (B + τ • Matrix.vecMulVec g.ofLp g.ofLp).PosDef := by
  -- The outer product is positive semidefinite, so its nonnegative multiple can be added.
  classical
  have hRank : (Matrix.vecMulVec g.ofLp g.ofLp).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star g.ofLp
  exact hB.add_posSemidef (hRank.smul hτ)

/-- Along the BFGS points, the canonical convex-Broyden matrices differ from the
BFGS matrices by a nonnegative outer product of the current gradient. -/
private theorem broydenMatricesAlong_dixonInvariant
    (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    (φ : ℕ → ℝ) (hφ : ∀ k, φ k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ Broyden.dixonCoefficientAlong F φ α x k ∧
      (Broyden.matricesAlong F φ 1 x k).PosDef ∧
      Broyden.matricesAlong F φ 1 x k =
        B k + Broyden.dixonCoefficientAlong F φ α x k •
          Matrix.vecMulVec (gradient F (x k)).ofLp (gradient F (x k)).ofLp := by
  -- Induct simultaneously on coefficient nonnegativity, definiteness, and rank-one form.
  have hRun := (BFGS.isTrajectory_iff F 1 x B α).mp h.trajectory
  induction k with
  | zero =>
      constructor
      · rw [Broyden.dixonCoefficientAlong_zero]
      constructor
      · rw [Broyden.matricesAlong_zero]
        simpa only [hRun.1] using hRun.2.2.1 0
      · rw [Broyden.matricesAlong_zero, Broyden.dixonCoefficientAlong_zero, zero_smul, add_zero,
          hRun.1]
  | succ k ih =>
      let s : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
      let g : EuclideanSpace ℝ (Fin n) := gradient F (x k)
      let y : EuclideanSpace ℝ (Fin n) := gradient F (x (k + 1)) - g
      let r : ℝ := dotProduct s.ofLp y.ofLp
      let τ : ℝ := Broyden.dixonCoefficientAlong F φ α x k
      let C : Matrix (Fin n) (Fin n) ℝ := Broyden.matricesAlong F φ 1 x k
      have hGeometry := bfgsStepGeometry h k
      have ha : 0 < α k := hGeometry.1
      have hBs : Matrix.mulVec (B k) s.ofLp = -(α k • g).ofLp := by
        simpa only [s, g] using hGeometry.2.2.2.1
      have horth : dotProduct s.ofLp (g + y).ofLp = 0 := by
        have hGradientSum : g + y = gradient F (x (k + 1)) := by
          dsimp only [g, y]
          abel
        calc
          dotProduct s.ofLp (g + y).ofLp =
              dotProduct s.ofLp (gradient F (x (k + 1))).ofLp := by rw [hGradientSum]
          _ = 0 := by
            simpa only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
              hGeometry.2.2.2.2.1
      have hr : 0 < r := by
        simpa only [r, s, y, g] using hGeometry.2.2.2.2.2
      have hτ : 0 ≤ τ := by simpa only [τ] using ih.1
      have hCpos : C.PosDef := by simpa only [C] using ih.2.1
      have hCeq : C = B k + τ • Matrix.vecMulVec g.ofLp g.ofLp := by
        simpa only [C, τ, g] using ih.2.2
      let aC : ℝ := α k + τ * r
      have haC : 0 < aC := by
        dsimp only [aC]
        exact add_pos_of_pos_of_nonneg ha (mul_nonneg hτ hr.le)
      have hCs : Matrix.mulVec C s.ofLp = -(aC • g).ofLp := by
        rw [hCeq]
        exact Broyden.add_gradientRankOne_mulVec (B k) hBs horth
      have hBfgsSame : BFGS.update C s y = BFGS.update (B k) s y :=
        BFGS.update_add_gradientRankOne (hRun.2.2.1 k) hCpos ha hτ hCeq hBs horth hr
      have hBroyden := Broyden.update_eq_bfgs_add_rankOne hCpos hCs horth hr
        (φ := φ k)
      have hCoefficientNonnegative : 0 ≤ φ k * aC / r :=
        div_nonneg (mul_nonneg (hφ k).1 haC.le) hr.le
      have hBsucc : B (k + 1) = BFGS.update (B k) s y := by
        simpa only [s, y, g] using hRun.2.2.2.2.2 k
      have hCname : Broyden.matricesAlong F φ 1 x k = C := rfl
      have hsName : x (k + 1) - x k = s := rfl
      have hyName : gradient F (x (k + 1)) - gradient F (x k) = y := rfl
      have hCoefficient : 0 ≤ Broyden.dixonCoefficientAlong F φ α x (k + 1) := by
        rw [Broyden.dixonCoefficientAlong_succ]
        exact hCoefficientNonnegative
      have hMatrix : Broyden.matricesAlong F φ 1 x (k + 1) =
          B (k + 1) + Broyden.dixonCoefficientAlong F φ α x (k + 1) •
            Matrix.vecMulVec (gradient F (x (k + 1))).ofLp
              (gradient F (x (k + 1))).ofLp := by
        rw [Broyden.matricesAlong_succ, Broyden.dixonCoefficientAlong_succ]
        rw [hBsucc, hCname, hsName, hyName]
        rw [hBroyden, hBfgsSame]
        have hGradientSum : g + y = gradient F (x (k + 1)) := by
          dsimp only [g, y]
          abel
        rw [hGradientSum]
      refine ⟨hCoefficient, ?_, hMatrix⟩
      rw [hMatrix]
      exact posDef_add_gradientRankOne (hRun.2.2.1 (k + 1)) _ hCoefficient

/-- Every parameter sequence in `Set.Icc 0 1` admits an identity-initialized
exact-line-search convex Broyden trajectory on the point sequence of an order-one BFGS
example. -/
theorem existsBroydenTrajectory (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    (φ : ℕ → ℝ) (hφ : ∀ k, φ k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Bφ : ℕ → Matrix (Fin n) (Fin n) ℝ) (αφ : ℕ → ℝ),
      Broyden.IsTrajectory F φ (1 : Matrix (Fin n) (Fin n) ℝ) x Bφ αφ := by
  -- Use the canonical matrices and the explicit Dixon scaling of each line-search step.
  let C : ℕ → Matrix (Fin n) (Fin n) ℝ := Broyden.matricesAlong F φ 1 x
  let τ : ℕ → ℝ := Broyden.dixonCoefficientAlong F φ α x
  let αφ : ℕ → ℝ := fun k ↦ α k + τ k *
    dotProduct (x (k + 1) - x k).ofLp
      (gradient F (x (k + 1)) - gradient F (x k)).ofLp
  have hRun := (BFGS.isTrajectory_iff F 1 x B α).mp h.trajectory
  obtain ⟨m, hm, hStrong⟩ := h.strongConvex
  have hConvex : ConvexOn ℝ Set.univ F := (hStrong.strictConvexOn hm).convexOn
  refine ⟨C, αφ, Broyden.IsTrajectory.ofConditions ?_ hRun.2.1 hφ ?_ ?_ ?_ ?_⟩
  · -- The canonical recursion starts from the identity matrix.
    exact Broyden.matricesAlong_zero F φ 1 x
  · -- Positive definiteness is one component of the global rank-one invariant.
    intro k
    simpa only [C] using (broydenMatricesAlong_dixonInvariant h φ hφ k).2.1
  · -- Orthogonality at the known next point certifies the rescaled exact search.
    intro k
    let s : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
    let g : EuclideanSpace ℝ (Fin n) := gradient F (x k)
    let y : EuclideanSpace ℝ (Fin n) := gradient F (x (k + 1)) - g
    let r : ℝ := dotProduct s.ofLp y.ofLp
    have hInvariant := broydenMatricesAlong_dixonInvariant h φ hφ k
    have hGeometry := bfgsStepGeometry h k
    have hCpos : (C k).PosDef := by simpa only [C] using hInvariant.2.1
    have hCeq : C k = B k + τ k • Matrix.vecMulVec g.ofLp g.ofLp := by
      simpa only [C, τ, g] using hInvariant.2.2
    have horthDot : dotProduct s.ofLp (g + y).ofLp = 0 := by
      have hGradientSum : g + y = gradient F (x (k + 1)) := by
        dsimp only [g, y]
        abel
      rw [hGradientSum]
      simpa only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        hGeometry.2.2.2.2.1
    have hBs : Matrix.mulVec (B k) s.ofLp = -(α k • g).ofLp := by
      simpa only [s, g] using hGeometry.2.2.2.1
    have hCs : Matrix.mulVec (C k) s.ofLp = -(αφ k • g).ofLp := by
      rw [hCeq]
      simpa only [αφ, τ, r, s, y, g] using
        Broyden.add_gradientRankOne_mulVec (B k) hBs horthDot
    have hsDirection : s = αφ k • BFGS.searchDirection (C k) g :=
      eq_smul_searchDirection_of_mulVec_eq_neg_smul hCpos hCs
    have hαφ : 0 < αφ k := by
      have hr : 0 < r := by
        simpa only [r, s, y, g] using hGeometry.2.2.2.2.2
      have hτ : 0 ≤ τ k := by
        simpa only [τ] using hInvariant.1
      dsimp only [αφ]
      exact add_pos_of_pos_of_nonneg hGeometry.1 (mul_nonneg hτ hr.le)
    have hStationary : inner ℝ (gradient F (x (k + 1)))
        (BFGS.searchDirection (C k) g) = 0 := by
      have hOrthogonal := hGeometry.2.2.2.2.1
      have hsName : x (k + 1) - x k = s := rfl
      rw [hsName, hsDirection, inner_smul_right] at hOrthogonal
      exact (mul_eq_zero.mp hOrthogonal).resolve_left hαφ.ne'
    apply LineSearch.IsExact.of_inner_gradient_eq_zero F hRun.2.1 hConvex
    · exact hαφ.le
    · have hEndpoint : x k + s = x (k + 1) := by
        dsimp only [s]
        abel
      rw [← hsDirection, hEndpoint]
      simpa only [g] using hStationary
  · -- The chosen step length reproduces the prescribed BFGS displacement.
    intro k
    let s : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
    let g : EuclideanSpace ℝ (Fin n) := gradient F (x k)
    let y : EuclideanSpace ℝ (Fin n) := gradient F (x (k + 1)) - g
    have hInvariant := broydenMatricesAlong_dixonInvariant h φ hφ k
    have hGeometry := bfgsStepGeometry h k
    have hCpos : (C k).PosDef := by simpa only [C] using hInvariant.2.1
    have hCeq : C k = B k + τ k • Matrix.vecMulVec g.ofLp g.ofLp := by
      simpa only [C, τ, g] using hInvariant.2.2
    have horthDot : dotProduct s.ofLp (g + y).ofLp = 0 := by
      have hGradientSum : g + y = gradient F (x (k + 1)) := by
        dsimp only [g, y]
        abel
      rw [hGradientSum]
      simpa only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        hGeometry.2.2.2.2.1
    have hBs : Matrix.mulVec (B k) s.ofLp = -(α k • g).ofLp := by
      simpa only [s, g] using hGeometry.2.2.2.1
    have hCs : Matrix.mulVec (C k) s.ofLp = -(αφ k • g).ofLp := by
      rw [hCeq]
      simpa only [αφ, τ, s, y, g] using
        Broyden.add_gradientRankOne_mulVec (B k) hBs horthDot
    have hsDirection : s = αφ k • BFGS.searchDirection (C k) g :=
      eq_smul_searchDirection_of_mulVec_eq_neg_smul hCpos hCs
    calc
      x (k + 1) = x k + s := by dsimp only [s]; abel
      _ = x k + αφ k • BFGS.searchDirection (C k) (gradient F (x k)) := by
        rw [hsDirection]
  · -- The canonical matrix recursion is exactly the required Broyden update.
    intro k
    exact Broyden.matricesAlong_succ F φ 1 x k

/-- Every identity-initialized exact-line-search convex Broyden trajectory starting at
the same point has the point sequence of the order-one BFGS example. -/
theorem broydenPoints_eq (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    {φ : ℕ → ℝ} {xφ : ℕ → EuclideanSpace ℝ (Fin n)}
    {Bφ : ℕ → Matrix (Fin n) (Fin n) ℝ} {αφ : ℕ → ℝ}
    (hRun : Broyden.IsTrajectory F φ (1 : Matrix (Fin n) (Fin n) ℝ) xφ Bφ αφ)
    (h_initial : xφ 0 = x₀) : xφ = x := by
  -- Couple point equality with the Dixon rank-one matrix relation at every index.
  have hBfgsRun := (BFGS.isTrajectory_iff F 1 x B α).mp h.trajectory
  obtain ⟨m, hm, hStrong⟩ := h.strongConvex
  have hStrict : StrictConvexOn ℝ Set.univ F := hStrong.strictConvexOn hm
  have hConvex : ConvexOn ℝ Set.univ F := hStrict.convexOn
  have hInvariant (k : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧ xφ k = x k ∧
      Bφ k = B k + τ • Matrix.vecMulVec (gradient F (x k)).ofLp
        (gradient F (x k)).ofLp := by
    induction k with
    | zero =>
        refine ⟨0, le_rfl, h_initial.trans h.initial.symm, ?_⟩
        rw [hRun.initial, hBfgsRun.1, zero_smul, add_zero]
    | succ k ih =>
        obtain ⟨τ, hτ, hx, hMatrix⟩ := ih
        let s : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
        let g : EuclideanSpace ℝ (Fin n) := gradient F (x k)
        let y : EuclideanSpace ℝ (Fin n) := gradient F (x (k + 1)) - g
        let r : ℝ := dotProduct s.ofLp y.ofLp
        let C : Matrix (Fin n) (Fin n) ℝ := Bφ k
        let aC : ℝ := α k + τ * r
        have hGeometry := bfgsStepGeometry h k
        have ha : 0 < α k := hGeometry.1
        have hr : 0 < r := by
          simpa only [r, s, y, g] using hGeometry.2.2.2.2.2
        have haC : 0 < aC := by
          dsimp only [aC]
          exact add_pos_of_pos_of_nonneg ha (mul_nonneg hτ hr.le)
        have hCpos : C.PosDef := by simpa only [C] using hRun.posDef k
        have hCeq : C = B k + τ • Matrix.vecMulVec g.ofLp g.ofLp := by
          simpa only [C, g] using hMatrix
        have horthDot : dotProduct s.ofLp (g + y).ofLp = 0 := by
          have hGradientSum : g + y = gradient F (x (k + 1)) := by
            dsimp only [g, y]
            abel
          rw [hGradientSum]
          simpa only [s, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
            hGeometry.2.2.2.2.1
        have hBs : Matrix.mulVec (B k) s.ofLp = -(α k • g).ofLp := by
          simpa only [s, g] using hGeometry.2.2.2.1
        have hCs : Matrix.mulVec C s.ofLp = -(aC • g).ofLp := by
          rw [hCeq]
          exact Broyden.add_gradientRankOne_mulVec (B k) hBs horthDot
        have hsDirection : s = aC • BFGS.searchDirection C g :=
          eq_smul_searchDirection_of_mulVec_eq_neg_smul hCpos hCs
        have hsNe : s ≠ 0 := by
          have hScaledNe :
              α k • BFGS.searchDirection (B k) (gradient F (x k)) ≠ 0 :=
            smul_ne_zero ha.ne' hGeometry.2.1
          intro hsZero
          apply hScaledNe
          have hsZeroRaw : x (k + 1) - x k = 0 := by
            simpa only [s] using hsZero
          exact hGeometry.2.2.1.symm.trans hsZeroRaw
        have hDirectionNe : BFGS.searchDirection C g ≠ 0 := by
          intro hdZero
          rw [hdZero, smul_zero] at hsDirection
          exact hsNe hsDirection
        have hStationary : inner ℝ (gradient F (x (k + 1)))
            (BFGS.searchDirection C g) = 0 := by
          have hOrthogonal := hGeometry.2.2.2.2.1
          have hsName : x (k + 1) - x k = s := rfl
          rw [hsName, hsDirection, inner_smul_right] at hOrthogonal
          exact (mul_eq_zero.mp hOrthogonal).resolve_left haC.ne'
        have hCandidateExact : LineSearch.IsExact F (x k)
            (BFGS.searchDirection C g) aC := by
          apply LineSearch.IsExact.of_inner_gradient_eq_zero F hBfgsRun.2.1 hConvex
          · exact haC.le
          · have hEndpoint : x k + s = x (k + 1) := by
              dsimp only [s]
              abel
            rw [← hsDirection, hEndpoint]
            simpa only [g] using hStationary
        have hRunExact : LineSearch.IsExact F (x k)
            (BFGS.searchDirection C g) (αφ k) := by
          simpa only [C, g, hx] using hRun.exact k
        have hParameter : αφ k = aC :=
          LineSearch.IsExact.eq_of_strictConvexOn hStrict hDirectionNe hRunExact hCandidateExact
        have hxNext : xφ (k + 1) = x (k + 1) := by
          calc
            xφ (k + 1) = xφ k + αφ k •
                BFGS.searchDirection (Bφ k) (gradient F (xφ k)) := hRun.point k
            _ = x k + aC • BFGS.searchDirection C g := by
              rw [hx, hParameter]
            _ = x k + s := by rw [← hsDirection]
            _ = x (k + 1) := by dsimp only [s]; abel
        have hBfgsSame : BFGS.update C s y = BFGS.update (B k) s y :=
          BFGS.update_add_gradientRankOne (hBfgsRun.2.2.1 k) hCpos ha hτ hCeq hBs
            horthDot hr
        have hBroyden := Broyden.update_eq_bfgs_add_rankOne hCpos hCs
          horthDot hr (φ := φ k)
        let τNext : ℝ := φ k * aC / r
        have hτNext : 0 ≤ τNext := by
          dsimp only [τNext]
          exact div_nonneg (mul_nonneg (hRun.parameter_mem k).1 haC.le) hr.le
        have hUpdateRun := hRun.update k
        rw [hx, hxNext] at hUpdateRun
        have hBsucc : B (k + 1) = BFGS.update (B k) s y := by
          simpa only [s, y, g] using hBfgsRun.2.2.2.2.2 k
        have hMatrixNext : Bφ (k + 1) = B (k + 1) + τNext •
            Matrix.vecMulVec (gradient F (x (k + 1))).ofLp
              (gradient F (x (k + 1))).ofLp := by
          rw [hUpdateRun]
          have hCname : Bφ k = C := rfl
          have hsName : x (k + 1) - x k = s := rfl
          have hyName : gradient F (x (k + 1)) - gradient F (x k) = y := rfl
          rw [hCname, hsName, hyName, hBroyden, hBfgsSame, ← hBsucc]
          have hGradientSum : g + y = gradient F (x (k + 1)) := by
            dsimp only [g, y]
            abel
          rw [hGradientSum]
        exact ⟨τNext, hτNext, hxNext, hMatrixNext⟩
  funext k
  obtain ⟨τ, hτ, hx, hMatrix⟩ := hInvariant k
  exact hx

/-- An equally initialized exact-line-search convex Broyden trajectory for an order-one
BFGS example never reaches the origin. -/
theorem broydenNonterminating (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    {φ : ℕ → ℝ} {xφ : ℕ → EuclideanSpace ℝ (Fin n)}
    {Bφ : ℕ → Matrix (Fin n) (Fin n) ℝ} {αφ : ℕ → ℝ}
    (hRun : Broyden.IsTrajectory F φ (1 : Matrix (Fin n) (Fin n) ℝ) xφ Bφ αφ)
    (h_initial : xφ 0 = x₀) : ∀ k, xφ k ≠ 0 := by
  -- Transfer nontermination through equality with the BFGS point sequence.
  rw [broydenPoints_eq h hRun h_initial]
  exact h.nonterminating

/-- An equally initialized exact-line-search convex Broyden trajectory for an order-one
BFGS example converges Q-superlinearly to the origin. -/
theorem broydenSuperlinear (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    {φ : ℕ → ℝ} {xφ : ℕ → EuclideanSpace ℝ (Fin n)}
    {Bφ : ℕ → Matrix (Fin n) (Fin n) ℝ} {αφ : ℕ → ℝ}
    (hRun : Broyden.IsTrajectory F φ (1 : Matrix (Fin n) (Fin n) ℝ) xφ Bφ αφ)
    (h_initial : xφ 0 = x₀) : QConvergence.IsSuperlinear xφ 0 := by
  -- Transfer Q-superlinear convergence through equality of point sequences.
  rw [broydenPoints_eq h hRun h_initial]
  exact h.superlinear

/-- An equally initialized exact-line-search convex Broyden trajectory for an order-one
BFGS example has Q-order exactly one at the origin. -/
theorem broydenOrder_eq_one (h : BFGS.IsOrderOneExample ε R F x₀ x B α)
    {φ : ℕ → ℝ} {xφ : ℕ → EuclideanSpace ℝ (Fin n)}
    {Bφ : ℕ → Matrix (Fin n) (Fin n) ℝ} {αφ : ℕ → ℝ}
    (hRun : Broyden.IsTrajectory F φ (1 : Matrix (Fin n) (Fin n) ℝ) xφ Bφ αφ)
    (h_initial : xφ 0 = x₀) : QConvergence.order xφ 0 = (1 : ENNReal) := by
  -- Transfer the exact Q-order through equality of point sequences.
  rw [broydenPoints_eq h hRun h_initial]
  exact h.orderEqOne

end BFGS.IsOrderOneExample
