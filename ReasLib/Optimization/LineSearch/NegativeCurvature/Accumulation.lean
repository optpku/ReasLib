/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Spectrum
public import ReasLib.Optimization.LineSearch.NegativeCurvature.Convergence
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
import ReasLib.Analysis.Normed.Convergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Accumulation points of negative-curvature line searches

Subsequential limits of a quadratic backtracking run with descent pairs
remain in the compact restricted initial sublevel set. With bounded
direction sequences and a twice continuously differentiable objective
on an open domain, a uniform descent-angle bound and a lower bound on
the linear direction norm relative to the gradient norm imply stationarity.
Unit directions for the least Hessian eigenvalues yield positive
semidefiniteness at the limit. The module also proves a zero-eigenvalue
result for unit Hessian eigenvector directions in finite dimension.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

noncomputable section

open Filter
open scoped Gradient InnerProduct Topology

namespace LineSearch

/-- Along a quadratic negative-curvature backtracking run in `D` with descent pairs,
each subsequential limit lies in the compact restricted initial sublevel. -/
theorem negativeCurvature_subseq_limit_mem_levelSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : Set E) (f : E → ℝ)
    (x s d : ℕ → E)
    (backtrackingExponent : ℕ → ℕ) (x₀ : E) (ρ γ : ℝ)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hx_mem : ∀ k, x k ∈ D)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    {xStar : E} {φ : ℕ → ℕ}
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    xStar ∈ negativeCurvatureLevelSet D f x₀ := by
  have hLevelEventually :
      ∀ᶠ n in atTop, (x ∘ φ) n ∈ negativeCurvatureLevelSet D f x₀ :=
    Filter.Eventually.of_forall fun n ↦
      negativeCurvature_iterates_mem_levelSet
        (D := D) (f := f) (x := x) (s := s) (d := d)
        (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
        hx_mem hLineSearch hDescentPair (φ n)
  -- Closedness of the compact level set keeps the subsequential limit inside the set.
  exact hLevelSetCompact.isClosed.mem_of_tendsto hxStar hLevelEventually

/-- For a quadratic negative-curvature backtracking run with bounded direction sequences
and compact restricted initial sublevel in an open twice continuously differentiable domain,
a positive descent-angle bound and a positive lower bound on the step norm relative to the
gradient norm force the Fréchet derivative to vanish at every subsequential limit. -/
theorem negativeCurvature_subseq_limit_hasFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : Set E) (f : E → ℝ)
    (x s d : ℕ → E)
    (backtrackingExponent : ℕ → ℕ) (x₀ : E) (ρ γ : ℝ)
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hx_mem : ∀ k, x k ∈ D)
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (c₁ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (hStepNormLowerBound :
      ∀ k, c₃ * ‖gradient f (x k)‖ ≤ ‖s k‖)
    (hDescentLowerBound :
      ∀ k, c₁ * ‖s k‖ * ‖gradient f (x k)‖ ≤ -inner ℝ (s k) (gradient f (x k)))
    {xStar : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) xStar := by
  have hxStar_level : xStar ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvature_subseq_limit_mem_levelSet D f x s d backtrackingExponent x₀ ρ γ
      hLevelSetCompact hx_mem hLineSearch hDescentPair hxStar
  have hxStar_mem : xStar ∈ D := hxStar_level.1
  have hGradientPairing :
      Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (nhds 0) :=
    negativeCurvatureDirectionMethod_gradientPairing_tendsto_zero
      D f x s d backtrackingExponent x₀ ρ γ
      hD hC2 hLevelSetCompact hx_mem hs_bounded hd_bounded hLineSearch hDescentPair
  have hGradient :
      Tendsto (fun k ↦ gradient f (x k)) atTop (nhds 0) := by
    -- The descent-angle and step-size lower bounds convert the pairing limit into `‖g_k‖ → 0`.
    refine
      Real.tendsto_zero_of_mul_norm_sq_le_storage
        (x := fun k ↦ gradient f (x k))
        (U := fun k ↦ -inner ℝ (s k) (gradient f (x k)))
        (mul_pos hc₁ hc₃) ?_ ?_
    · intro k
      have hStepMul :
          c₃ * ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ ‖s k‖ * ‖gradient f (x k)‖ := by
        have hmul :=
          mul_le_mul_of_nonneg_right
            (hStepNormLowerBound k)
            (norm_nonneg (gradient f (x k)))
        simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hScaled :
          c₁ * c₃ * ‖gradient f (x k)‖ ^ (2 : ℕ) ≤
            c₁ * ‖s k‖ * ‖gradient f (x k)‖ := by
        nlinarith [hStepMul, hc₁]
      exact le_trans hScaled (hDescentLowerBound k)
    · simpa using hGradientPairing.neg
  have hC2xStar := hC2.contDiffAt (hD.mem_nhds hxStar_mem)
  have hGradAtLimit : gradient f xStar = 0 :=
    tendsto_nhds_unique
      ((hC2xStar.continuousAt_gradient (by decide)).tendsto.comp hxStar)
      (hGradient.comp hφ.tendsto_atTop)
  have hDifferentiable : DifferentiableAt ℝ f xStar :=
    (hC2xStar.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).differentiableAt_one
  exact (ReasLib.isCriticalPoint_iff_hasFDerivAt_zero ℝ f xStar).mp
    ((ReasLib.isCriticalPoint_iff_gradient_eq_zero f xStar).mpr ⟨hGradAtLimit, hDifferentiable⟩)

private theorem negativeCurvature_eigenvalues_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x d : ℕ → E} {leastEigenvalueSeq : ℕ → ℝ}
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit : ∀ k, ‖d k‖ = 1)
    (hCurvature : Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (nhds 0)) :
    Tendsto leastEigenvalueSeq atTop (nhds 0) := by
  refine hCurvature.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  simpa only [hDirectionUnit k, one_pow, mul_one] using
    hessianQuadraticAt_eq_mul_normSq_of_eigenvector (hLeastEigenDirection k)

/-- For a quadratic negative-curvature backtracking run with bounded direction sequences
and compact restricted initial sublevel in an open twice continuously differentiable Euclidean
domain, unit directions belonging to the least Hessian matrix eigenvalues force the Hessian
at every subsequential limit to be positive semidefinite. -/
theorem negativeCurvature_subseq_limit_hessian_psd
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x s d : ℕ → EuclideanSpace ℝ (Fin n))
    (backtrackingExponent : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ γ : ℝ)
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hx_mem : ∀ k, x k ∈ D)
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (leastEigenvalueSeq : ℕ → ℝ)
    (hLeastEigenvalue :
      ∀ k, IsLeast
        {μ : ℝ |
          Module.End.HasEigenvalue (Matrix.toEuclideanLin (ConvexAnalysis.hessian f (x k))) μ}
        (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit : ∀ k, ‖d k‖ = 1)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    HasPositiveSemidefiniteHessianAt f xStar := by
  have hxStar_level : xStar ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvature_subseq_limit_mem_levelSet D f x s d backtrackingExponent x₀ ρ γ
      hLevelSetCompact hx_mem hLineSearch hDescentPair hxStar
  have hxStar_mem : xStar ∈ D := hxStar_level.1
  have hC2xStar : ContDiffAt ℝ 2 f xStar :=
    hC2.contDiffAt (hD.mem_nhds hxStar_mem)
  have hLeastSubseq :
      Tendsto (fun k ↦ leastEigenvalueSeq (φ k)) atTop (nhds 0) :=
    (negativeCurvature_eigenvalues_tendsto_zero hLeastEigenDirection hDirectionUnit
      (negativeCurvatureDirectionMethod_curvature_tendsto_zero
        D f x s d backtrackingExponent x₀ ρ γ
        hD hC2 hLevelSetCompact hx_mem hs_bounded hd_bounded hLineSearch hDescentPair)).comp
      hφ.tendsto_atTop
  refine hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint
    hC2xStar.differentiableAt_gradient_of_two ?_
  -- A fixed negative quadratic direction would bound the least eigenvalues away from zero.
  intro hIndef
  rcases (isIndefinitePoint_iff f xStar).1 hIndef with ⟨y, hyNeg⟩
  have hy : y ≠ 0 := by
    intro hy0
    subst hy0
    simp [hessianQuadraticAt] at hyNeg
  have hy_sq_pos : 0 < ‖y‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hHessianCont :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ hessianAt f z) xStar := by
    -- `hessianAt` is `fderiv ℝ (gradient f)` at a `C²` point.
    simpa [hessianAt] using
      hC2.continuousAt_fderiv_gradient hD hxStar_mem
  have hQuadraticSubseq :
      Tendsto (fun k ↦ hessianQuadraticAt f (x (φ k)) y) atTop
        (nhds (hessianQuadraticAt f xStar y)) := by
    have hApply :
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ hessianAt f z y) xStar :=
      hHessianCont.clm_apply continuousAt_const
    have hQuadCont :
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ hessianQuadraticAt f z y) xStar := by
      simpa [hessianQuadraticAt] using continuousAt_const.inner hApply
    exact hQuadCont.tendsto.comp hxStar
  have hHalfNeg :
      hessianQuadraticAt f xStar y < hessianQuadraticAt f xStar y / 2 := by
    nlinarith [hyNeg]
  have hEventuallyNeg :
      ∀ᶠ k in atTop, hessianQuadraticAt f (x (φ k)) y < hessianQuadraticAt f xStar y / 2 := by
    exact hQuadraticSubseq.eventually (Iio_mem_nhds hHalfNeg)
  let lambdaBarrier : ℝ := (hessianQuadraticAt f xStar y / 2) / ‖y‖ ^ (2 : ℕ)
  have hlambdaBarrier_neg : lambdaBarrier < 0 := by
    dsimp [lambdaBarrier]
    have hHalfNeg' : hessianQuadraticAt f xStar y / 2 < 0 := by
      nlinarith [hyNeg]
    exact div_neg_of_neg_of_pos hHalfNeg' hy_sq_pos
  have hEventuallyLe :
      ∀ᶠ k in atTop, leastEigenvalueSeq (φ k) ≤ lambdaBarrier := by
    filter_upwards [hEventuallyNeg] with k hk
    have hRayleighLower :
        leastEigenvalueSeq (φ k) * ‖y‖ ^ (2 : ℕ) ≤
          hessianQuadraticAt f (x (φ k)) y :=
      leastEigenvalue_mul_normSq_le_hessianQuadraticAt
        (f := f) (z := x (φ k)) (y := y) (lambda := leastEigenvalueSeq (φ k))
        hy
        (hC2.contDiffAt (hD.mem_nhds (hx_mem (φ k))))
        (by simpa only [hessianMatrix_toEuclideanLin, hessianAt_eq_hessian] using
          hLeastEigenvalue (φ k))
    exact (le_div_iff₀ hy_sq_pos).2 (le_trans hRayleighLower (le_of_lt hk))
  have hEventuallyGt :
      ∀ᶠ k in atTop, lambdaBarrier / 2 < leastEigenvalueSeq (φ k) := by
    have hHalfBarrier : lambdaBarrier / 2 < 0 := by
      nlinarith [hlambdaBarrier_neg]
    exact hLeastSubseq.eventually (Ioi_mem_nhds hHalfBarrier)
  rcases hEventuallyLe.exists_forall_of_atTop with ⟨Nle, hNle⟩
  rcases hEventuallyGt.exists_forall_of_atTop with ⟨Ngt, hNgt⟩
  let N : ℕ := max Nle Ngt
  have hLe : leastEigenvalueSeq (φ N) ≤ lambdaBarrier := hNle N (le_max_left _ _)
  have hGt : lambdaBarrier / 2 < leastEigenvalueSeq (φ N) := hNgt N (le_max_right _ _)
  have hBarrierOrder : lambdaBarrier < lambdaBarrier / 2 := by
    nlinarith [hlambdaBarrier_neg]
  have hLt : leastEigenvalueSeq (φ N) < lambdaBarrier / 2 := by
    exact lt_of_le_of_lt hLe hBarrierOrder
  exact not_lt_of_ge (le_of_lt hGt) hLt

/-- For a quadratic negative-curvature backtracking run in a finite-dimensional real
inner-product space with bounded direction sequences and compact restricted initial sublevel in
an open twice continuously differentiable domain, unit Hessian eigenvector directions imply that
zero is an eigenvalue of the Hessian at every subsequential limit. -/
theorem negativeCurvature_subseq_limit_hessian_hasEigenvalue_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Set E) (f : E → ℝ)
    (x s d : ℕ → E)
    (backtrackingExponent : ℕ → ℕ) (x₀ : E) (ρ γ : ℝ)
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSetCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hx_mem : ∀ k, x k ∈ D)
    (hs_bounded : Bornology.IsBounded (Set.range s))
    (hd_bounded : Bornology.IsBounded (Set.range d))
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (leastEigenvalueSeq : ℕ → ℝ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hDirectionUnit : ∀ k, ‖d k‖ = 1)
    {xStar : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    Module.End.HasEigenvalue (hessianAt f xStar).toLinearMap 0 := by
  have hxStar_level : xStar ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvature_subseq_limit_mem_levelSet D f x s d backtrackingExponent x₀ ρ γ
      hLevelSetCompact hx_mem hLineSearch hDescentPair hxStar
  have hxStar_mem : xStar ∈ D := hxStar_level.1
  have hHessianCont :
      ContinuousAt (fun z : E ↦ hessianAt f z) xStar := by
    -- The Hessian operator varies continuously on the `C²` domain.
    simpa [hessianAt] using
      hC2.continuousAt_fderiv_gradient hD hxStar_mem
  have hLeastSubseq :
      Tendsto (fun k ↦ leastEigenvalueSeq (φ k)) atTop (nhds 0) :=
    (negativeCurvature_eigenvalues_tendsto_zero hLeastEigenDirection hDirectionUnit
      (negativeCurvatureDirectionMethod_curvature_tendsto_zero
        D f x s d backtrackingExponent x₀ ρ γ
        hD hC2 hLevelSetCompact hx_mem hs_bounded hd_bounded hLineSearch hDescentPair)).comp
      hφ.tendsto_atTop
  have hdSubseq_sphere :
      ∀ k, d (φ k) ∈ Metric.sphere (0 : E) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [hDirectionUnit (φ k)]
  -- Compactness of the unit sphere supplies a nonzero limit of the eigenvector directions.
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq hdSubseq_sphere with
    ⟨dBar, hdBar_sphere, ψ, hψ, hψTendsto⟩
  have hxSubSub :
      Tendsto (fun k ↦ x (φ (ψ k))) atTop (nhds xStar) := by
    change Tendsto (((x ∘ φ) ∘ ψ)) atTop (nhds xStar)
    exact hxStar.comp hψ.tendsto_atTop
  have hLeastSubSub :
      Tendsto (fun k ↦ leastEigenvalueSeq (φ (ψ k))) atTop (nhds 0) := by
    change Tendsto (((fun k ↦ leastEigenvalueSeq (φ k)) ∘ ψ)) atTop (nhds 0)
    exact hLeastSubseq.comp hψ.tendsto_atTop
  have hdSubSub :
      Tendsto (fun k ↦ d (φ (ψ k))) atTop (nhds dBar) := by
    change Tendsto (((fun k ↦ d (φ k)) ∘ ψ)) atTop (nhds dBar)
    exact hψTendsto
  have hLeft :
      Tendsto
        (fun k ↦ hessianAt f (x (φ (ψ k))) (d (φ (ψ k))))
        atTop
        (nhds (hessianAt f xStar dBar)) := by
    have hHessianAlong :
        Tendsto (fun k ↦ hessianAt f (x (φ (ψ k)))) atTop (nhds (hessianAt f xStar)) :=
      hHessianCont.tendsto.comp hxSubSub
    -- Apply the continuous evaluation map to the convergent operator and direction subsequences.
    exact
      (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
        (Filter.Tendsto.prodMk_nhds hHessianAlong hψTendsto)
  have hRight :
      Tendsto
        (fun k ↦ hessianAt f (x (φ (ψ k))) (d (φ (ψ k))))
        atTop
        (nhds 0) := by
    have hEigenEq :
        (fun k ↦ hessianAt f (x (φ (ψ k))) (d (φ (ψ k)))) =ᶠ[atTop]
          fun k ↦ leastEigenvalueSeq (φ (ψ k)) • d (φ (ψ k)) := by
      exact Filter.Eventually.of_forall fun k ↦ hLeastEigenDirection (φ (ψ k))
    have hSmul :
        Tendsto (fun k ↦ leastEigenvalueSeq (φ (ψ k)) • d (φ (ψ k))) atTop
          (nhds ((0 : ℝ) • dBar)) := by
      exact hLeastSubSub.smul hdSubSub
    exact Tendsto.congr' hEigenEq.symm (by simpa using (hSmul : Tendsto
      (fun k ↦ leastEigenvalueSeq (φ (ψ k)) • d (φ (ψ k))) atTop
      (nhds ((0 : ℝ) • dBar))))
  have hZeroVector :
      hessianAt f xStar dBar = 0 :=
    tendsto_nhds_unique hLeft hRight
  have hdBar_ne : dBar ≠ 0 := by
    have hdBar_norm : ‖dBar‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hdBar_sphere
    exact norm_ne_zero_iff.mp (by simp [hdBar_norm])
  -- Package the limiting nonzero direction as a `0`-eigenvector of the Hessian operator.
  exact Module.End.hasEigenvalue_of_hasEigenvector <|
    (Module.End.hasEigenvector_iff).2 <|
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hZeroVector), hdBar_ne⟩

end LineSearch
