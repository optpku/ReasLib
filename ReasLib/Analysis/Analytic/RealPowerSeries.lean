/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Real.Interval
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ReasLib.Analysis.SpecificLimits.GeometricSeries
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-- A formal real power series centered at `a`, specified by its sequence of coefficients. -/
structure FormalPowerSeriesCenteredAt (a : ℝ) where
  coeff : ℕ → ℝ

/-- The convergence radius of the scalar formal multilinear series associated to the coefficients. -/
noncomputable def FormalPowerSeriesCenteredAt.radiusOfConvergence {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) : ENNReal :=
  (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius

/-- The convergence radius equals that of the associated scalar formal multilinear series. -/
lemma FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  rfl

/-- A centered scalar formal partial sum equals the finite sum of its monomial terms. -/
lemma FormalPowerSeriesCenteredAt.partialSum_eq
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (N : ℕ) (x : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ f.coeff).partialSum N (x - a) =
      (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n) := by
  simp [FormalMultilinearSeries.partialSum, smul_eq_mul, mul_comm]

/-- The centered scalar formal series sum equals the sum of its monomial terms. -/
lemma FormalPowerSeriesCenteredAt.sum_eq
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (x : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (x - a) =
      ∑' n, f.coeff n * (x - a) ^ n := by
  simpa [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) f.coeff (x - a))

/-- The sum of a centered real power series is continuous at every point strictly inside its convergence radius. -/
lemma FormalPowerSeriesCenteredAt.continuousAt
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hRadiusEq : f.radiusOfConvergence = p.radius := by
    simpa [p] using FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f
  have hRpos : 0 < f.radiusOfConvergence :=
    lt_of_le_of_lt (by simp) hx
  have hpPos : 0 < p.radius := by
    simpa [hRadiusEq] using hRpos
  have hShifted : HasFPowerSeriesOnBall (fun y : ℝ => p.sum (y - a)) p a p.radius := by
    simpa [zero_add] using (p.hasFPowerSeriesOnBall hpPos).comp_sub a
  have hxRadius : ENNReal.ofReal |x - a| < p.radius := by
    simpa [hRadiusEq] using hx
  have hxBall : x ∈ Metric.eball a p.radius := by
    have hxDist : ENNReal.ofReal (dist x a) < p.radius := by
      simpa [Real.dist_eq] using hxRadius
    exact Metric.mem_eball.mpr (by simpa [edist_dist] using hxDist)
  have hAnalytic : AnalyticAt ℝ (fun y : ℝ => p.sum (y - a)) x :=
    hShifted.analyticAt_of_mem hxBall
  have hCont : ContinuousAt (fun y : ℝ => p.sum (y - a)) x :=
    hAnalytic.continuousAt
  simpa only [p, FormalPowerSeriesCenteredAt.sum_eq] using hCont

/-- Summability of a centered real power series bounds the distance from its center by its convergence radius. -/
lemma FormalPowerSeriesCenteredAt.ofReal_abs_sub_le_radius_of_summable
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    ENNReal.ofReal |x - a| ≤ f.radiusOfConvergence := by
  have hAbsNonneg : 0 ≤ |x - a| := abs_nonneg (x - a)
  let r : NNReal := ⟨|x - a|, hAbsNonneg⟩
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hsNorm : Summable (fun n : ℕ => ‖f.coeff n‖ * ‖x - a‖ ^ n) := by
    have hsNormMul : Summable (fun n : ℕ => ‖f.coeff n * (x - a) ^ n‖) := hs.norm
    simpa [norm_mul, norm_pow] using hsNormMul
  have hsRadius : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) := by
    simpa [p, r, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hsNorm
  have hleRadius : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm (r := r) hsRadius
  have hcoer : ENNReal.ofReal |x - a| = (r : ENNReal) := by
    simpa [r] using (ENNReal.ofReal_eq_coe_nnreal hAbsNonneg)
  have hleRadius' : ENNReal.ofReal |x - a| ≤ p.radius := by
    rw [hcoer]
    exact hleRadius
  have hRadiusEq : f.radiusOfConvergence = p.radius :=
    FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f
  calc
    ENNReal.ofReal |x - a| ≤ p.radius := hleRadius'
    _ = f.radiusOfConvergence := hRadiusEq.symm

/-- A centered real power series is not summable outside its convergence radius. -/
theorem FormalPowerSeriesCenteredAt.diverges_outside_radius {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : f.radiusOfConvergence < ENNReal.ofReal |x - a|) :
    ¬Summable (fun n : ℕ => f.coeff n * (x - a) ^ n) :=
  by
    intro hs
    have hle : ENNReal.ofReal |x - a| ≤ f.radiusOfConvergence :=
      FormalPowerSeriesCenteredAt.ofReal_abs_sub_le_radius_of_summable f hs
    exact (not_le_of_gt hx) hle

/-- A centered real power series converges absolutely strictly inside its convergence radius. -/
theorem FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    Summable (fun n : ℕ => |f.coeff n * (x - a) ^ n|) :=
  by
    let r : NNReal := ⟨|x - a|, abs_nonneg (x - a)⟩
    let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
    have hcoer : ENNReal.ofReal |x - a| = (r : ENNReal) := by
      simpa [r] using (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (x - a)))
    have hRadiusEq : f.radiusOfConvergence = p.radius := by
      simpa [p] using FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f
    have hr : (r : ENNReal) < p.radius := by
      have hx' : ENNReal.ofReal |x - a| < p.radius := by
        simpa [hRadiusEq] using hx
      rw [hcoer] at hx'
      exact hx'
    have hsNorm : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) :=
      p.summable_norm_mul_pow hr
    have hsNorm' : Summable (fun n : ℕ => ‖f.coeff n‖ * ‖x - a‖ ^ n) := by
      simpa [p, r, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hsNorm
    simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hsNorm'

/-- The partial sums converge uniformly on every strict centered compact subinterval, and the sum is continuous inside the convergence radius. -/
theorem FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals {a r : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence) :
    TendstoUniformlyOn
        (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n))
        (fun x => ∑' n, f.coeff n * (x - a) ^ n)
        Filter.atTop
        (Set.Icc (a - r) (a + r))
      ∧
      ∀ x : ℝ,
        ENNReal.ofReal |x - a| < f.radiusOfConvergence →
          ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hRadiusEq : f.radiusOfConvergence = p.radius := by
    simpa [p] using FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f
  have hRpos : 0 < f.radiusOfConvergence :=
    lt_trans (ENNReal.ofReal_pos.mpr hr0) hrR
  have hpPos : 0 < p.radius := by
    simpa [hRadiusEq] using hRpos
  have hShifted : HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
    simpa [zero_add] using (p.hasFPowerSeriesOnBall hpPos).comp_sub a
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hrR with
      ⟨ρ, hρleft, hρright⟩
  have hrρ : r < (ρ : ℝ) :=
    (ENNReal.ofReal_lt_coe_iff (le_of_lt hr0)).1 hρleft
  have hρlt : (ρ : ENNReal) < p.radius := by
    simpa [hRadiusEq] using hρright
  have hUniformBall : TendstoUniformlyOn
      (fun N x => p.partialSum N (x - a))
      (fun x => p.sum (x - a))
      Filter.atTop
      (Metric.ball a (ρ : ℝ)) :=
    hShifted.tendstoUniformlyOn' hρlt
  have hSubset : Set.Icc (a - r) (a + r) ⊆ Metric.ball a (ρ : ℝ) := by
    simpa only [Real.closedBall_eq_Icc] using (Metric.closedBall_subset_ball (x := a) hrρ)
  have hUniformIcc : TendstoUniformlyOn
      (fun N x => p.partialSum N (x - a))
      (fun x => p.sum (x - a))
      Filter.atTop
      (Set.Icc (a - r) (a + r)) :=
    hUniformBall.mono hSubset
  have hUniformTarget : TendstoUniformlyOn
      (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n))
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      Filter.atTop
      (Set.Icc (a - r) (a + r)) := by
    simpa only [p, FormalPowerSeriesCenteredAt.partialSum_eq,
      FormalPowerSeriesCenteredAt.sum_eq] using hUniformIcc
  refine ⟨hUniformTarget, ?_⟩
  intro x hx
  exact FormalPowerSeriesCenteredAt.continuousAt f hx

/-- The convergence ball of the scalar formal multilinear series is the region defined by the absolute displacement from the center. -/
lemma FormalPowerSeriesCenteredAt.eball_eq
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    Metric.eball a (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  ext x
  constructor
  · intro hx
    have hxDist : ENNReal.ofReal (dist x a) < (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
      simpa [edist_dist] using Metric.mem_eball.mp hx
    have hxAbs : ENNReal.ofReal |x - a| < (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
      simpa [Real.dist_eq] using hxDist
    simpa [FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius] using hxAbs
  · intro hx
    have hxAbs : ENNReal.ofReal |x - a| < (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
      simpa [FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius] using hx
    have hxDist : ENNReal.ofReal (dist x a) < (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
      simpa [Real.dist_eq] using hxAbs
    exact Metric.mem_eball.mpr (by simpa [edist_dist] using hxDist)

/-- The derivative of the centered scalar series sum has the evaluated formal derivative series as its power series on the convergence ball. -/
lemma FormalPowerSeriesCenteredAt.hasFPowerSeriesOnBall_deriv
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    HasFPowerSeriesOnBall
      (fun x => deriv (fun y => (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (y - a)) x)
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)))
      a
      (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hpPos : 0 < p.radius := by
    simpa [FormalPowerSeriesCenteredAt.radiusOfConvergence, p] using hRpos
  have hShifted : HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
    simpa [zero_add] using (p.hasFPowerSeriesOnBall hpPos).comp_sub a
  have hFDeriv : HasFPowerSeriesOnBall (fderiv ℝ (fun y : ℝ => p.sum (y - a))) p.derivSeries a p.radius :=
    hShifted.fderiv
  have hComp : HasFPowerSeriesOnBall
      (fun x => ((fderiv ℝ (fun y : ℝ => p.sum (y - a)) x) : ℝ →L[ℝ] ℝ) 1)
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries p.derivSeries))
      a p.radius :=
    ((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).comp_hasFPowerSeriesOnBall hFDeriv
  refine hComp.congr ?_
  intro x hx
  simpa [fderiv_deriv, p]

/-- The partial sums of the evaluated formal derivative series equal the sums of the derived scalar coefficients. -/
lemma FormalPowerSeriesCenteredAt.derivSeries_partialSum_eq
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    (fun N x =>
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)).partialSum N (x - a)))
      =
    (fun N x =>
      (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n)) ) := by
  funext N x
  simp [FormalMultilinearSeries.partialSum, smul_eq_mul, mul_comm]

/-- The sum of a centered real power series with positive convergence radius is differentiable throughout its convergence region. -/
lemma FormalPowerSeriesCenteredAt.differentiableOn
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hpPos : 0 < p.radius := by
    simpa [p] using hRpos
  have hShifted : HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
    simpa [zero_add] using (p.hasFPowerSeriesOnBall hpPos).comp_sub a
  have hDiffOnBall : DifferentiableOn ℝ (fun x : ℝ => p.sum (x - a)) (EMetric.ball a p.radius) :=
    hShifted.differentiableOn
  have hRewriteP : (fun x : ℝ => p.sum (x - a)) = (fun x => ∑' n, f.coeff n * (x - a) ^ n) := by
    funext x
    exact FormalPowerSeriesCenteredAt.sum_eq f x
  have hBallEq : EMetric.ball a p.radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
    simpa [p] using
      FormalPowerSeriesCenteredAt.eball_eq (a := a) f
  rw [hRewriteP, hBallEq] at hDiffOnBall
  exact hDiffOnBall

/-- A centered real power series with positive convergence radius is differentiable inside that radius, and its derived partial sums converge uniformly to the derivative on strict centered compact subintervals. -/
theorem FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}
    ∧
      ∀ r : ℝ,
        0 < r →
          ENNReal.ofReal r < f.radiusOfConvergence →
            TendstoUniformlyOn
              (fun N x => (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n))
              )
              (fun x => deriv (fun y => ∑' n, f.coeff n * (y - a) ^ n) x)
              Filter.atTop
              (Set.Icc (a - r) (a + r)) :=
by
  refine ⟨
    FormalPowerSeriesCenteredAt.differentiableOn
      (a := a) f hRpos,
    ?_⟩
  intro r hr0 hrR
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ f.coeff
  have hRadiusEq : f.radiusOfConvergence = p.radius := by
    simpa [p] using FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f
  have hDerivSeriesBall : HasFPowerSeriesOnBall
      (fun x => deriv (fun y => p.sum (y - a)) x)
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries p.derivSeries))
      a
      p.radius := by
    simpa [p] using
      FormalPowerSeriesCenteredAt.hasFPowerSeriesOnBall_deriv
        (a := a) f hRpos
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hrR with
      ⟨ρ, hρleft, hρright⟩
  have hrρ : r < (ρ : ℝ) :=
    (ENNReal.ofReal_lt_coe_iff (le_of_lt hr0)).1 hρleft
  have hρlt : (ρ : ENNReal) < p.radius := by
    simpa [hRadiusEq] using hρright
  have hUniformBall : TendstoUniformlyOn
      (fun N x => ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        p.derivSeries).partialSum N (x - a)))
      (fun x => deriv (fun y => p.sum (y - a)) x)
      Filter.atTop
      (Metric.ball a (ρ : ℝ)) := by
    simpa using hDerivSeriesBall.tendstoUniformlyOn' hρlt
  have hSubset : Set.Icc (a - r) (a + r) ⊆ Metric.ball a (ρ : ℝ) := by
    simpa only [Real.closedBall_eq_Icc] using (Metric.closedBall_subset_ball (x := a) hrρ)
  have hUniformIcc : TendstoUniformlyOn
      (fun N x => ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        p.derivSeries).partialSum N (x - a)))
      (fun x => deriv (fun y => p.sum (y - a)) x)
      Filter.atTop
      (Set.Icc (a - r) (a + r)) :=
    hUniformBall.mono hSubset
  have hRewriteDerived :
      (fun N x => ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        p.derivSeries).partialSum N (x - a)))
      =
      (fun N x => (Finset.range N).sum
        (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n))) := by
    simpa [p] using
      FormalPowerSeriesCenteredAt.derivSeries_partialSum_eq
        (a := a) f
  have hUniformIcc' : TendstoUniformlyOn
      (fun N x => (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n)))
      (fun x => deriv (fun y => p.sum (y - a)) x)
      Filter.atTop
      (Set.Icc (a - r) (a + r)) := by
    rw [← hRewriteDerived]
    exact hUniformIcc
  have hRewriteP : (fun x : ℝ => p.sum (x - a)) = (fun x => ∑' n, f.coeff n * (x - a) ^ n) := by
    funext x
    exact FormalPowerSeriesCenteredAt.sum_eq f x
  have hDerivEq :
      (fun x => deriv (fun y => p.sum (y - a)) x)
      =
      (fun x => deriv (fun y => ∑' n, f.coeff n * (y - a) ^ n) x) := by
    funext x
    simpa [hRewriteP]
  rw [hDerivEq] at hUniformIcc'
  change TendstoUniformlyOn
      (fun N x => (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n)))
      (fun x => deriv (fun y => ∑' n, f.coeff n * (y - a) ^ n) x)
      Filter.atTop
      (Set.Icc (a - r) (a + r))
  exact hUniformIcc'

/-- The continuous real function given by a single monomial term of a centered power series. -/
noncomputable def FormalPowerSeriesCenteredAt.termContinuousMap
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => f.coeff n * (x - a) ^ n,
    continuous_const.mul ((continuous_id.sub continuous_const).pow n)⟩

/-- Evaluating a monomial continuous map gives its coefficient times the centered power. -/
lemma FormalPowerSeriesCenteredAt.termContinuousMap_apply
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) (x : ℝ) :
    f.termContinuousMap n x = f.coeff n * (x - a) ^ n := rfl

/-- The supremum norms of the monomial terms restricted to a compact interval inside the convergence region form a summable series. -/
lemma FormalPowerSeriesCenteredAt.summable_norm_restrict_termContinuousMap
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    Summable (fun n : ℕ =>
      ‖(FormalPowerSeriesCenteredAt.termContinuousMap (a := a) f n).restrict
        (⟨Set.uIcc y z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
  let r : ℝ := max |y - a| |z - a|
  have hr_nonneg : 0 ≤ r :=
    le_trans (abs_nonneg (y - a)) (le_max_left |y - a| |z - a|)
  have hr_lt_radius : ENNReal.ofReal r < f.radiusOfConvergence := by
    have hmaxENN : max (ENNReal.ofReal |y - a|) (ENNReal.ofReal |z - a|) < f.radiusOfConvergence :=
      max_lt_iff.mpr ⟨hsub Set.left_mem_uIcc, hsub Set.right_mem_uIcc⟩
    simpa [r, ENNReal.ofReal_max] using hmaxENN
  have hx_at_r : ENNReal.ofReal |(a + r) - a| < f.radiusOfConvergence := by
    have hSub : (a + r) - a = r := by ring
    calc
      ENNReal.ofReal |(a + r) - a| = ENNReal.ofReal |r| := by simp [hSub]
      _ = ENNReal.ofReal r := by simp [abs_of_nonneg hr_nonneg]
      _ < f.radiusOfConvergence := hr_lt_radius
  have hsAbs : Summable (fun n : ℕ => |f.coeff n * ((a + r) - a) ^ n|) :=
    FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius (a := a) (x := a + r) f hx_at_r
  have hsMajorant : Summable (fun n : ℕ => |f.coeff n| * r ^ n) := by
    have hsAbs' : Summable (fun n : ℕ => |f.coeff n * r ^ n|) := by
      have hEqSeries : (fun n : ℕ => |f.coeff n * ((a + r) - a) ^ n|)
          = (fun n : ℕ => |f.coeff n * r ^ n|) := by
        funext n
        have hSub : (a + r) - a = r := by ring
        rw [hSub]
      rw [← hEqSeries]
      exact hsAbs
    have hEqSeries' : (fun n : ℕ => |f.coeff n * r ^ n|) = (fun n : ℕ => |f.coeff n| * r ^ n) := by
      funext n
      have hrpow_nonneg : 0 ≤ r ^ n := pow_nonneg hr_nonneg n
      simp [abs_mul, abs_of_nonneg hrpow_nonneg]
    rw [← hEqSeries']
    exact hsAbs'
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc y z, isCompact_uIcc⟩
  have hbound : ∀ n : ℕ,
      ‖(FormalPowerSeriesCenteredAt.termContinuousMap (a := a) f n).restrict K‖
        ≤ |f.coeff n| * r ^ n := by
    intro n
    refine (ContinuousMap.norm_le
      (f := (FormalPowerSeriesCenteredAt.termContinuousMap (a := a) f n).restrict K)
      (C0 := mul_nonneg (abs_nonneg _) (pow_nonneg hr_nonneg _))).2 ?_
    intro x
    have hxK : (x : ℝ) ∈ Set.uIcc y z := x.2
    have hx_le : |(x : ℝ) - a| ≤ r := by
      simpa [r] using
        Real.abs_sub_le_max_abs_sub_of_mem_uIcc
          (a := a) (y := y) (z := z) hxK
    have hpow : |(x : ℝ) - a| ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (abs_nonneg ((x : ℝ) - a)) hx_le n
    have hmul : |f.coeff n| * |(x : ℝ) - a| ^ n ≤ |f.coeff n| * r ^ n :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg (f.coeff n))
    calc
      ‖(FormalPowerSeriesCenteredAt.termContinuousMap (a := a) f n).restrict K x‖
        = |f.coeff n * ((x : ℝ) - a) ^ n| := by
          rfl
      _ = |f.coeff n| * |(x : ℝ) - a| ^ n := by
          simp [abs_mul, abs_pow]
      _ ≤ |f.coeff n| * r ^ n := hmul
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hsMajorant

/-- On an unordered compact interval inside the convergence region, the integral of a centered real power series equals the sum of its termwise integrals. -/
theorem FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series {a y z : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    (∫ x in y..z, (∑' n : ℕ, f.coeff n * (x - a) ^ n)) =
      ∑' n : ℕ,
        f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) :=
by
  have _ : 0 < f.radiusOfConvergence := hRpos
  let g : ℕ → C(ℝ, ℝ) :=
    fun n => FormalPowerSeriesCenteredAt.termContinuousMap (a := a) f n
  have hsumEq :
      (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n) =
        (fun x : ℝ => ∑' n : ℕ, g n x) := by
    funext x
    simp [g, FormalPowerSeriesCenteredAt.termContinuousMap]
  have hSummableNorm : Summable (fun n : ℕ =>
      ‖(g n).restrict (⟨Set.uIcc y z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    simpa [g] using
      FormalPowerSeriesCenteredAt.summable_norm_restrict_termContinuousMap
        (a := a) (y := y) (z := z) f hsub
  have hInterchange :
      (∫ x in y..z, (∑' n : ℕ, g n x)) = (∑' n : ℕ, ∫ x in y..z, g n x) := by
    have hEq : (∑' n : ℕ, ∫ x in y..z, g n x) = ∫ x in y..z, ∑' n : ℕ, g n x :=
      intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := y) (b := z)
        (f := g) hSummableNorm
    exact hEq.symm
  calc
    (∫ x in y..z, (∑' n : ℕ, f.coeff n * (x - a) ^ n))
      = (∫ x in y..z, (∑' n : ℕ, g n x)) := by simpa [hsumEq]
    _ = (∑' n : ℕ, ∫ x in y..z, g n x) := hInterchange
    _ = ∑' n : ℕ,
          f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) := by
        refine tsum_congr ?_
        intro n
        change (∫ x in y..z, f.coeff n * (x - a) ^ n) = _
        rw [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) a]
        simp [integral_pow, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

namespace ReasLib

/-- Summability throughout a centered real interval implies summability at every positive strict subradius. -/
lemma summable_mul_pow_of_subradius
    (a : ℝ) {r ε : ℝ} (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo (a - r) (a + r),
        Summable (fun n : ℕ => c n * (x - a) ^ n))
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    Summable (fun n : ℕ => c n * (r - ε) ^ n) := by
  have hx0 : a + (r - ε) ∈ Set.Ioo (a - r) (a + r) := by
    refine Set.mem_Ioo.mpr ?_
    constructor <;> linarith
  have hsumx0 :
      Summable (fun n : ℕ => c n * ((a + (r - ε)) - a) ^ n) :=
    hsummable (a + (r - ε)) hx0
  simpa only [add_sub_cancel_left] using hsumx0

/-- A uniform bound on coefficients scaled by powers of a positive number gives an inverse-power coefficient bound. -/
lemma abs_coeff_le_mul_inv_pow
    (c : ℕ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ n : ℕ, |c n * ρ ^ n| ≤ K) :
    ∀ n : ℕ, |c n| ≤ K * (ρ⁻¹) ^ n := by
  intro n
  have hAbsMul : |c n * ρ ^ n| = |c n| * ρ ^ n := by
    calc
      |c n * ρ ^ n| = |c n| * |ρ ^ n| := abs_mul (c n) (ρ ^ n)
      _ = |c n| * ρ ^ n := by
            rw [abs_of_nonneg (pow_nonneg (le_of_lt hρ) n)]
  have hScaled : |c n| * ρ ^ n ≤ K := by
    rw [← hAbsMul]
    exact hK n
  have hMulRight :
      (|c n| * ρ ^ n) * (ρ⁻¹) ^ n ≤ K * (ρ⁻¹) ^ n := by
    exact
      mul_le_mul_of_nonneg_right hScaled
        (pow_nonneg (inv_nonneg.mpr (le_of_lt hρ)) n)
  have hPowCancel : ρ ^ n * (ρ⁻¹) ^ n = (1 : ℝ) := by
    calc
      ρ ^ n * (ρ⁻¹) ^ n = (ρ * ρ⁻¹) ^ n := by
        simpa using (mul_pow ρ (ρ⁻¹) n).symm
      _ = (1 : ℝ) ^ n := by
            simp [hρ.ne']
      _ = 1 := by simp
  calc
    |c n| = (|c n| * ρ ^ n) * (ρ⁻¹) ^ n := by
      calc
        |c n| = |c n| * 1 := by simp
        _ = |c n| * (ρ ^ n * (ρ⁻¹) ^ n) := by rw [hPowCancel]
        _ = (|c n| * ρ ^ n) * (ρ⁻¹) ^ n := by ring
    _ ≤ K * (ρ⁻¹) ^ n := hMulRight

/-- A real power series summable on a centered open interval has a positive inverse-power coefficient bound at every positive strict subradius. -/
theorem powerSeries_coeff_le_of_subradius
    (a : ℝ)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo (a - r) (a + r),
        Summable (fun n : ℕ => c n * (x - a) ^ n))
    (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |c n| ≤ C * ((r - ε)⁻¹) ^ n := by
  have hρε : 0 < r - ε := sub_pos.mpr hεr
  have hSummableScaled :
      Summable (fun n : ℕ => c n * (r - ε) ^ n) :=
    summable_mul_pow_of_subradius
      a c hsummable hr hε0 hεr
  have hcauchy :
      CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, c n * (r - ε) ^ n) := by
    simpa using hSummableScaled.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨B, hBnorm⟩ :=
    exists_norm_le_of_cauchySeq (f := fun n : ℕ => c n * (r - ε) ^ n) hcauchy
  have hB : ∀ n : ℕ, |c n * (r - ε) ^ n| ≤ B := by
    intro n
    simpa [Real.norm_eq_abs] using hBnorm n
  have hBabs : ∀ n : ℕ, |c n * (r - ε) ^ n| ≤ |B| := by
    intro n
    exact le_trans (hB n) (le_abs_self B)
  have hCoeff : ∀ n : ℕ, |c n| ≤ |B| * ((r - ε)⁻¹) ^ n :=
    abs_coeff_le_mul_inv_pow c hρε hBabs
  refine ⟨|B| + 1, ?_, ?_⟩
  · positivity
  · intro n
    have hPowNonneg : 0 ≤ ((r - ε)⁻¹) ^ n := by
      exact pow_nonneg (inv_nonneg.mpr (le_of_lt hρε)) n
    have hMonotone :
        |B| * ((r - ε)⁻¹) ^ n ≤ (|B| + 1) * ((r - ε)⁻¹) ^ n := by
      have hLe : |B| ≤ |B| + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hLe hPowNonneg
    exact le_trans (hCoeff n) hMonotone

/-- A real power series summable on a centered open interval has absolutely summable factorial-weighted shifted coefficients at the center of every positive subinterval. -/
theorem summable_abs_shifted_coeff_of_Ioo_subset
    (a : ℝ)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo (a - r) (a + r),
        Summable (fun n : ℕ => c n * (x - a) ^ n))
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo (a - r) (a + r)) :
    ∀ m : ℕ,
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              (b - a) ^ n * c (n + m)|) := by
  intro m
  have hDistLt : |b - a| < r := by
    have hCenter :=
      Real.center_distance_le_sub_of_Ioo_subset a b r s hs hsub
    simpa [abs_sub_comm] using hCenter.2
  let ε : ℝ := (r - |b - a|) / 2
  have hε0 : 0 < ε := by
    dsimp [ε]
    linarith [hDistLt]
  have hεr : ε < r := by
    dsimp [ε]
    linarith [hDistLt, abs_nonneg (b - a)]
  have hρ0 : 0 < r - ε := sub_pos.mpr hεr
  have hDistSubradius : |b - a| < r - ε := by
    dsimp [ε]
    linarith [hDistLt]
  obtain ⟨C, hC0, hCbound⟩ :=
    powerSeries_coeff_le_of_subradius
      a hr c hsummable ε hε0 hεr
  let A : ℕ → ℝ := fun n =>
    ((Nat.factorial (n + m) : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
      (b - a) ^ n
  let target : ℕ → ℝ := fun n => |A n * c (n + m)|
  let majorant : ℕ → ℝ := fun n => C * |A n * ((r - ε)⁻¹) ^ (n + m)|
  have hSummableBase :
      Summable (fun n : ℕ => |A n * ((r - ε)⁻¹) ^ (n + m)|) := by
    simpa [A, mul_assoc, mul_left_comm, mul_comm] using
      summable_abs_scaledGeometricSeries
        (r - ε) (b - a) m hρ0 hDistSubradius
  have hSummableMajorant : Summable majorant := by
    simpa [majorant] using hSummableBase.mul_left C
  have hTargetNonneg : ∀ n : ℕ, 0 ≤ target n := by
    intro n
    exact abs_nonneg (A n * c (n + m))
  have hPointwise : ∀ n : ℕ, target n ≤ majorant n := by
    intro n
    have hCoeff : |c (n + m)| ≤ C * ((r - ε)⁻¹) ^ (n + m) := hCbound (n + m)
    have hPowNonneg : 0 ≤ ((r - ε)⁻¹) ^ (n + m) := by
      exact pow_nonneg (inv_nonneg.mpr (le_of_lt hρ0)) (n + m)
    have hMulCoeff :
        |A n| * |c (n + m)| ≤ |A n| * (C * ((r - ε)⁻¹) ^ (n + m)) := by
      exact mul_le_mul_of_nonneg_left hCoeff (abs_nonneg (A n))
    have hAbsMajorant :
        |A n * ((r - ε)⁻¹) ^ (n + m)| = |A n| * ((r - ε)⁻¹) ^ (n + m) := by
      rw [abs_mul, abs_of_nonneg hPowNonneg]
    calc
      target n = |A n| * |c (n + m)| := by
        dsimp [target]
        rw [abs_mul]
      _ ≤ |A n| * (C * ((r - ε)⁻¹) ^ (n + m)) := hMulCoeff
      _ = C * (|A n| * ((r - ε)⁻¹) ^ (n + m)) := by ring
      _ = C * |A n * ((r - ε)⁻¹) ^ (n + m)| := by rw [hAbsMajorant]
      _ = majorant n := by rfl
  have hSummableTarget : Summable target :=
    hSummableMajorant.of_nonneg_of_le hTargetNonneg hPointwise
  have hTargetEq :
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - a) ^ n * c (n + m)|) = target := by
    funext n
    simp [target, A, mul_assoc]
  rw [hTargetEq]
  exact hSummableTarget

end ReasLib
