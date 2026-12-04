/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.SecantDegeneration
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Secant degeneration in planar DFP

The free secant coefficient is the preceding normalized secant curvature
times the current inverse Hessian determinant. Strong convexity bounds the
curvature below, so decay of the coefficient forces the determinant to vanish.

For a twice continuously differentiable strongly convex objective, a planar
secant iteration with positive weak Wolfe steps has a unique minimizer.
If the iterates fail to converge to it, the free coefficient is eventually
bounded above by a constant times the product of adjacent step lengths.
The inverse Hessian approximations remain bounded in operator norm, while
their determinants and smallest eigenvalues tend to zero.
-/

public section

noncomputable section

open Set Filter
open scoped Matrix Topology ContDiff

namespace DFP.PlanarConvergence.SecantDegeneration

/-- Differentiation of an affine line identifies the derivative with the gradient inner product. -/
theorem hasDerivAt_line_objective {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} (hf : Differentiable ℝ f)
    (x v : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (inner ℝ (gradient f (x + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v |>.const_add x
  have hcomp := (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  convert! hcomp using 1
  simp only [inner_gradient_left]

/-- A twice continuously differentiable strongly convex function has Hessian quadratic form bounded below by its convexity constant. -/
theorem hessianLowerBound_of_strongConvex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hstrong : StrongConvexOn Set.univ μ f) (x v : F) :
    μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v := by
  have horder : (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
  have hgradient : Differentiable ℝ (gradient f) := by
    rw [horder] at hf
    exact hf.gradient_succ.differentiable_one
  have hdiff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hconvex := strongConvexOn_iff_convex.mp hstrong
  have hlineConvex : ConvexOn ℝ Set.univ
      (fun t : ℝ ↦ f (x + t • v) - μ / 2 * ‖x + t • v‖ ^ 2) := by
    have h := hconvex.comp_affineMap (AffineMap.lineMap x (x + v))
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module',
      add_sub_cancel_left, add_comm] using h
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ f (x + s • v) - μ / 2 * ‖x + s • v‖ ^ 2)
      (inner ℝ (gradient f (x + t • v)) v - μ * inner ℝ (x + t • v) v) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const v |>.const_add x
    have hquad := hline.norm_sq.const_mul (μ / 2)
    have hquad' : HasDerivAt (fun s : ℝ ↦ μ / 2 * ‖x + s • v‖ ^ 2)
        (μ * inner ℝ (x + t • v) v) t := by
      convert! hquad using 1
      simp only [real_inner_comm v (x + t • v)]
      ring
    exact (hasDerivAt_line_objective hdiff x v t).sub hquad'
  have hmono : Monotone
      (fun t : ℝ ↦ inner ℝ (gradient f (x + t • v)) v - μ * inner ℝ (x + t • v) v) := by
    have h := hlineConvex.monotoneOn_deriv
      (fun t _ ↦ (hderiv t).differentiableAt)
    intro a b hab
    simpa only [(hderiv a).deriv, (hderiv b).deriv] using h (mem_univ a) (mem_univ b) hab
  have hlineZero : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add x
  have hgradLine := (hgradient (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hlineZero
  have hinner := hgradLine.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hlinear := (hlineZero.inner ℝ (hasDerivAt_const (0 : ℝ) v)).const_mul μ
  have hsecond := hinner.sub hlinear
  have hnonneg := hsecond.nonneg_of_monotone hmono
  simpa only [zero_smul, add_zero, inner_zero_right, zero_add,
    real_inner_self_eq_norm_sq, sub_nonneg] using hnonneg


/-- The displacement between consecutive points of a planar secant iteration. -/
def step (iteration : DFP.SecantIteration 2) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  iteration.point (k + 1) - iteration.point k

/-- The displacement definition unfolds to the difference of consecutive iterates. -/
theorem step_def (iteration : DFP.SecantIteration 2) (k : ℕ) :
    step iteration k = iteration.point (k + 1) - iteration.point k := by
  rfl

/-- The gradient secant between consecutive points of a planar secant iteration. -/
def secant (iteration : DFP.SecantIteration 2) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  gradient iteration.objective (iteration.point (k + 1)) -
    gradient iteration.objective (iteration.point k)

/-- The gradient secant definition unfolds to the difference of consecutive gradients. -/
theorem secant_def (iteration : DFP.SecantIteration 2) (k : ℕ) :
    secant iteration k = gradient iteration.objective (iteration.point (k + 1)) -
      gradient iteration.objective (iteration.point k) := by
  rfl

/-- The normalized inner product of a step and its gradient secant. -/
def curvature (iteration : DFP.SecantIteration 2) (k : ℕ) : ℝ :=
  inner ℝ (step iteration k) (secant iteration k) / ‖step iteration k‖ ^ 2

/-- The curvature definition unfolds to the normalized step-secant inner product. -/
theorem curvature_def (iteration : DFP.SecantIteration 2) (k : ℕ) :
    curvature iteration k = inner ℝ (step iteration k) (secant iteration k) /
      ‖step iteration k‖ ^ 2 := by
  rfl

/-- The source-indexed coefficient given by preceding curvature times the determinant of the current inverse Hessian. -/
def freeCoefficient (iteration : DFP.SecantIteration 2) (k : ℕ) : ℝ :=
  curvature iteration (k - 1) * (iteration.inverseHessian k).det

/-- The coefficient definition unfolds to preceding curvature times the current inverse-Hessian determinant. -/
theorem freeCoefficient_def (iteration : DFP.SecantIteration 2) (k : ℕ) :
    freeCoefficient iteration k = curvature iteration (k - 1) *
      (iteration.inverseHessian k).det := by
  rfl

/-- At a successor index, the coefficient is the normalized secant inner product times the successor inverse-Hessian determinant. -/
theorem freeCoefficient_succ (iteration : DFP.SecantIteration 2) (k : ℕ) :
    freeCoefficient iteration (k + 1) =
      (inner ℝ (secant iteration k) (step iteration k) / ‖step iteration k‖ ^ 2) *
        (iteration.inverseHessian (k + 1)).det := by
  rw [freeCoefficient_def, Nat.add_sub_cancel, curvature_def, real_inner_comm]

/-- Strong convexity gives a lower bound on every normalized secant curvature under positive step lengths. -/
theorem curvature_lower (iteration : DFP.SecantIteration 2) {μ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k) (k : ℕ) : μ ≤ curvature iteration k := by
  have h := DFP.SecantIteration.normalizedOrbitCurvatureLowerBound iteration hf hμ
    hlower k (hStep k)
  simpa only [curvature_def, step_def, secant_def, normalizedSecantCurvature,
    real_inner_comm] using h

/-- The source-indexed coefficient is positive under strong convexity and positive step lengths. -/
theorem freeCoefficient_pos (iteration : DFP.SecantIteration 2) {μ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k) (k : ℕ) :
    0 < freeCoefficient iteration k := by
  rw [freeCoefficient_def]
  exact mul_pos (hμ.trans_le (curvature_lower iteration hf hμ hlower hStep (k - 1)))
    (iteration.inverseHessianPosDef k).det_pos

/-- The source-indexed coefficient satisfies an adjacent-step product bound and converges to zero under nonconvergence. -/
theorem sourceFreeCoefficientDegeneration (iteration : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ iteration.objective
      (iteration.point k) (iteration.point (k + 1) - iteration.point k))
    {xstar : EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ z, iteration.objective xstar ≤ iteration.objective z)
    (hnot : ¬ Tendsto iteration.point atTop (𝓝 xstar)) :
    (∃ C > 0, ∀ᶠ k in atTop, 0 < freeCoefficient iteration k ∧
      freeCoefficient iteration k ≤ C * ‖step iteration (k - 1)‖ * ‖step iteration k‖) ∧
      Tendsto (freeCoefficient iteration) atTop (𝓝 0) := by
  have hcore := DFP.SecantIteration.orbitFreeCoefficientDegeneration iteration hf hμ
    hlower hStep hw hmin hnot
  have hshift : Tendsto (fun k ↦ freeCoefficient iteration (k + 1)) atTop (𝓝 0) := by
    simpa only [freeCoefficient_succ, step_def, secant_def] using hcore.2
  refine ⟨?_, (tendsto_add_atTop_iff_nat 1).mp hshift⟩
  obtain ⟨C, hC, hbound⟩ := hcore.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  have hprevious : N ≤ k - 1 := by omega
  have hindex : k - 1 + 1 = k := by omega
  have hraw := hN (k - 1) hprevious
  simpa only [hindex, freeCoefficient_def, curvature_def, step_def, secant_def,
    real_inner_comm] using hraw

/-- Convergence of the source coefficient to zero forces the inverse-Hessian determinants to converge to zero. -/
theorem determinant_tendsto_zero (iteration : DFP.SecantIteration 2) {μ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k)
    (hfree : Tendsto (freeCoefficient iteration) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (iteration.inverseHessian k).det) atTop (𝓝 0) := by
  have hbound (k : ℕ) : (iteration.inverseHessian k).det ≤ freeCoefficient iteration k / μ := by
    apply (le_div_iff₀ hμ).mpr
    have hκ := curvature_lower iteration hf hμ hlower hStep (k - 1)
    have hdet := (iteration.inverseHessianPosDef k).det_pos.le
    simpa only [freeCoefficient_def, mul_comm] using mul_le_mul_of_nonneg_right hκ hdet
  have hupper : Tendsto (fun k ↦ freeCoefficient iteration k / μ) atTop (𝓝 0) := by
    simpa only [zero_div] using hfree.div_const μ
  exact squeeze_zero (fun k ↦ (iteration.inverseHessianPosDef k).det_pos.le) hbound hupper

/-- The Rayleigh form of a Hermitian planar matrix is bounded above by its largest ordered eigenvalue. -/
theorem quadraticForm_le_maxEigenvalue {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A u) u ≤ hA.eigenvalues₀ 0 := by
  let T := Matrix.toEuclideanLin A
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have happly (v : EuclideanSpace ℝ (Fin 2)) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) A v = T v := by
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) ↦ L v) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
  let q := fun v : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} ↦
    inner ℝ (T v) v / ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  have hbounded : BddAbove (Set.range q) := by
    refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖, ?_⟩
    rintro z ⟨v, rfl⟩
    have hnorm := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient_le_norm v
    have hnorm' : |q v| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
      simpa only [q, ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
        happly] using hnorm
    exact (le_abs_self _).trans hnorm'
  have heigen : Module.End.HasEigenvalue T (⨆ v, q v) := by
    convert! hs.hasEigenvalue_iSup_of_finiteDimensional using 1
  obtain ⟨i, hi⟩ := hs.exists_eigenvalues_eq finrank_euclideanSpace heigen
  have hune : u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  have hunit : inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A u) u ≤ ⨆ v, q v := by
    have hbound := le_ciSup hbounded (⟨u, hune⟩ : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})
    simpa only [q, hu, one_pow, div_one, happly] using hbound
  have hmax : (⨆ v, q v) ≤ hA.eigenvalues₀ 0 := by
    rw [← hi, Matrix.IsHermitian.eigenvalues₀]
    exact hs.eigenvalues_antitone finrank_euclideanSpace (Fin.zero_le i)
  exact hunit.trans hmax

/-- The product of the two ordered Hermitian eigenvalues of a planar matrix equals its determinant. -/
theorem orderedEigenvalues_product {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 1 * hA.eigenvalues₀ 0 = A.det := by
  have hprod : A.det = ∏ i : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ i := by
    rw [hA.det_eq_prod_eigenvalues]
    exact (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm.prod_comp
      hA.eigenvalues₀
  let eigenvalues : Fin 2 → ℝ := fun i ↦ hA.eigenvalues₀ i
  have hprod' : A.det = ∏ i : Fin 2, eigenvalues i := hprod
  exact calc
    eigenvalues 1 * eigenvalues 0 = eigenvalues 0 * eigenvalues 1 := mul_comm _ _
    _ = ∏ i : Fin 2, eigenvalues i := (Fin.prod_univ_two eigenvalues).symm
    _ = A.det := hprod'.symm

/-- Every ordered eigenvalue of a positive-definite planar matrix is positive. -/
theorem orderedEigenvalue_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (i : Fin (Fintype.card (Fin 2))) : 0 < hA.isHermitian.eigenvalues₀ i := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin 2)))
  have hp := hA.eigenvalues_pos (e i)
  simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using hp

/-- The first coordinate of the planar frame matrix represents the corresponding Euclidean Rayleigh form. -/
theorem frame_first_quadratic (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A u) u =
      ((EuclideanPlane.frame u).transpose * A * EuclideanPlane.frame u) 0 0 := by
  have hoperator : Matrix.toEuclideanCLM (𝕜 := ℝ) A u =
      WithLp.toLp 2 (A *ᵥ WithLp.ofLp u) := by
    simpa only [WithLp.toLp_ofLp] using Matrix.toEuclideanCLM_toLp A (WithLp.ofLp u)
  rw [hoperator, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    planarFrameFirstColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The normalized secant direction gives a positive lower bound on the inverse-Hessian Rayleigh form, which is bounded by the largest ordered eigenvalue. -/
theorem source_maxEigenvalue_lower (iteration : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ iteration.objective
      (iteration.point k) (iteration.point (k + 1) - iteration.point k)) :
    ∃ M > 0, ∀ k,
      let u := ‖step iteration k‖⁻¹ • step iteration k
      1 / M ≤ inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (iteration.inverseHessian (k + 1)) u) u ∧
        inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (iteration.inverseHessian (k + 1)) u) u ≤
          (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 0 := by
  obtain ⟨M, hM, hbounds⟩ := DFP.SecantIteration.secantBoundsAlongOrbit iteration
    hf hμ hlower hStep hw
  refine ⟨M, hM, ?_⟩
  intro k
  let u := ‖step iteration k‖⁻¹ • step iteration k
  let v := ‖step iteration k‖⁻¹ • secant iteration k
  let R := EuclideanPlane.frame u
  let K := R.transpose * iteration.inverseHessian (k + 1) * R
  have hs : 0 < ‖step iteration k‖ := by
    simpa only [step_def] using DFP.SecantIteration.orbitStepNormPos iteration k (hStep k)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs.ne']
  have hv : ‖v‖ ≤ M := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, ← div_eq_inv_mul]
    apply (div_le_iff₀ hs).mpr
    simpa only [secant_def, step_def] using (hbounds k).1
  have hκ : μ ≤ inner ℝ u v := by
    simpa only [u, v, step_def, secant_def] using
      DFP.SecantIteration.normalizedOrbitCurvatureLowerBound iteration hf hμ hlower k (hStep k)
  have hκpos := hμ.trans_le hκ
  have hκupper : inner ℝ u v ≤ M := by
    have hpair := real_inner_le_norm u v
    rw [hu, one_mul] at hpair
    exact hpair.trans hv
  have hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    dsimp only [R, u]
    exact normalizedStepFrameOrthogonal (step iteration k) (norm_pos_iff.mp hs)
  have hK : K.PosDef := orthogonalCoordinatesPosDef
    (iteration.inverseHessianPosDef (k + 1)) hR
  have hsec : iteration.inverseHessian (k + 1) *ᵥ WithLp.ofLp v = WithLp.ofLp u := by
    simpa only [u, v, step_def, secant_def] using
      DFP.SecantIteration.normalizedOrbitSecantEquation iteration k
  have hsecK : K *ᵥ ![inner ℝ u v, inner ℝ (EuclideanPlane.perp u) v] = ![1, 0] :=
    planarSecantFrameSpecification (iteration.inverseHessian (k + 1)) u v hu hsec
  have hentry := secantLongitudinal hK.isHermitian hκpos.ne' hsecK
  have hterm : 0 ≤ K 1 1 * inner ℝ (EuclideanPlane.perp u) v ^ 2 / (inner ℝ u v) ^ 2 :=
    div_nonneg (mul_nonneg (hK.diag_pos (i := 1)).le (sq_nonneg _)) (sq_nonneg _)
  have hdiag : 1 / inner ℝ u v ≤ K 0 0 := by
    rw [hentry]
    exact le_add_of_nonneg_right hterm
  have hfrac : 1 / M ≤ 1 / inner ℝ u v :=
    div_le_div_of_nonneg_left zero_le_one hκpos hκupper
  have hphysical : inner ℝ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (iteration.inverseHessian (k + 1)) u) u = K 0 0 :=
    frame_first_quadratic (iteration.inverseHessian (k + 1)) u
  exact ⟨(hfrac.trans hdiag).trans_eq hphysical.symm,
    quadraticForm_le_maxEigenvalue (iteration.inverseHessianPosDef (k + 1)).isHermitian u hu⟩

/-- Determinant decay and the longitudinal eigenvalue lower bound imply convergence of the smallest ordered eigenvalue to zero. -/
theorem source_smallestEigenvalue_tendsto_zero (iteration : DFP.SecantIteration 2)
    {μ c₁ c₂ : ℝ} (hf : ContDiff ℝ 2 iteration.objective) (hμ : 0 < μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤
      inner ℝ (fderiv ℝ (gradient iteration.objective) z v) v)
    (hStep : ∀ k, 0 < iteration.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ iteration.objective
      (iteration.point k) (iteration.point (k + 1) - iteration.point k))
    (hdet : Tendsto (fun k ↦ (iteration.inverseHessian k).det) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (iteration.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1)
      atTop (𝓝 0) := by
  obtain ⟨M, hM, hmax⟩ := source_maxEigenvalue_lower iteration hf hμ hlower hStep hw
  have hbound (k : ℕ) :
      (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1 ≤
        M * (iteration.inverseHessian (k + 1)).det := by
    have hlowerMax := (hmax k).1.trans (hmax k).2
    have hscaled : 1 ≤ M * (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 0 := by
      nlinarith [(div_le_iff₀ hM).mp hlowerMax]
    have hpositive := (orderedEigenvalue_pos (iteration.inverseHessianPosDef (k + 1)) 1).le
    have hproduct := orderedEigenvalues_product
      (iteration.inverseHessianPosDef (k + 1)).isHermitian
    calc
      (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1 =
          1 * (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1 := by ring
      _ ≤ (M * (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 0) *
          (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1 :=
        mul_le_mul_of_nonneg_right hscaled hpositive
      _ = M * ((iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1 *
          (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 0) := by ring
      _ = M * (iteration.inverseHessian (k + 1)).det := by rw [hproduct]
  have hdetShift : Tendsto (fun k ↦ (iteration.inverseHessian (k + 1)).det) atTop (𝓝 0) :=
    hdet.comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun k ↦ M * (iteration.inverseHessian (k + 1)).det) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdetShift.const_mul M
  have hminimum : Tendsto
      (fun k ↦ (iteration.inverseHessianPosDef (k + 1)).isHermitian.eigenvalues₀ 1)
      atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (orderedEigenvalue_pos (iteration.inverseHessianPosDef (k + 1)) 1).le)
      hbound hupper
  exact (tendsto_add_atTop_iff_nat 1).mp hminimum

/-- A collection of positivity, product-bound, boundedness, and limit estimates for a planar secant iteration. -/
structure DegenerationEstimates (iteration : DFP.SecantIteration 2) : Prop where
  /-- Positivity of the source coefficient from index one onward. -/
  positive : ∀ k, 1 ≤ k → 0 < freeCoefficient iteration k
  /-- An eventual adjacent-step product bound for the source coefficient. -/
  product_bound : ∃ C > 0, ∀ᶠ k in atTop,
    freeCoefficient iteration k ≤ C * ‖step iteration (k - 1)‖ * ‖step iteration k‖
  /-- Convergence of the source coefficient to zero. -/
  coefficient_limit : Tendsto (freeCoefficient iteration) atTop (𝓝 0)
  /-- A uniform bound on the complete inverse-Hessian operator sequence. -/
  operator_bound : ∃ B > 0, ∀ k,
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (iteration.inverseHessian k)‖ ≤ B
  /-- Convergence of inverse-Hessian determinants to zero. -/
  determinant_limit : Tendsto (fun k ↦ (iteration.inverseHessian k).det) atTop (𝓝 0)
  /-- Convergence of the smallest ordered eigenvalue to zero. -/
  smallest_eigenvalue_limit : Tendsto
    (fun k ↦ (iteration.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1) atTop (𝓝 0)

/-- Construct the complete planar degeneration estimate package from its six laws. -/
def DegenerationEstimates.ofFields (iteration : DFP.SecantIteration 2)
    (positive : ∀ k, 1 ≤ k → 0 < freeCoefficient iteration k)
    (product_bound : ∃ C > 0, ∀ᶠ k in atTop,
      freeCoefficient iteration k ≤ C * ‖step iteration (k - 1)‖ * ‖step iteration k‖)
    (coefficient_limit : Tendsto (freeCoefficient iteration) atTop (𝓝 0))
    (operator_bound : ∃ B > 0, ∀ k,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (iteration.inverseHessian k)‖ ≤ B)
    (determinant_limit : Tendsto (fun k ↦ (iteration.inverseHessian k).det) atTop (𝓝 0))
    (smallest_eigenvalue_limit : Tendsto
      (fun k ↦ (iteration.inverseHessianPosDef k).isHermitian.eigenvalues₀ 1) atTop (𝓝 0)) :
    DegenerationEstimates iteration :=
  { positive
    product_bound
    coefficient_limit
    operator_bound
    determinant_limit
    smallest_eigenvalue_limit }

/-- A strongly convex planar secant iteration has a unique minimizer, and nonconvergence yields the stated degeneration estimates. -/
theorem planarDegeneration (iteration : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective)
    (hstrong : StrongConvexOn Set.univ μ iteration.objective)
    (hμ : 0 < μ) (hStep : ∀ k, 0 < iteration.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ iteration.objective
      (iteration.point k) (iteration.point (k + 1) - iteration.point k)) :
    ∃! xstar : EuclideanSpace ℝ (Fin 2),
      (∀ z, iteration.objective xstar ≤ iteration.objective z) ∧
        (¬ Tendsto iteration.point atTop (𝓝 xstar) → DegenerationEstimates iteration) := by
  have hlower := hessianLowerBound_of_strongConvex hf hstrong
  obtain ⟨xstar, hmin, hunique⟩ := existsUniqueGlobalMinimizerOfHessian hf hμ hlower
  refine ⟨xstar, ⟨hmin, ?_⟩, ?_⟩
  · intro hnot
    obtain ⟨hproduct, hlimit⟩ := sourceFreeCoefficientDegeneration iteration hf hμ hlower
      hStep hw hmin hnot
    have hdet := determinant_tendsto_zero iteration hf hμ hlower hStep hlimit
    have hop := DFP.SecantIteration.orbitInverseHessianBoundedOfNonconvergence iteration
      hf hμ hlower hStep hw hmin hnot
    obtain ⟨C, hC, hbound⟩ := hproduct
    have hbound' : ∃ C > 0, ∀ᶠ k in atTop,
        freeCoefficient iteration k ≤ C * ‖step iteration (k - 1)‖ * ‖step iteration k‖ :=
      ⟨C, hC, hbound.mono (fun k hk ↦ hk.2)⟩
    exact DegenerationEstimates.ofFields iteration
      (fun k _ ↦ freeCoefficient_pos iteration hf hμ hlower hStep k)
      hbound' hlimit hop hdet
      (source_smallestEigenvalue_tendsto_zero iteration hf hμ hlower hStep hw hdet)
  · intro z hz
    exact hunique z hz.1

end DFP.PlanarConvergence.SecantDegeneration
