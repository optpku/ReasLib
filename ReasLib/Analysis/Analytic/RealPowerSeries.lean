/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Series.RootTest
public import ReasLib.Analysis.SpecialFunctions.Pow
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecificLimits.Normed

public import ReasLib.Analysis.Real.Interval
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ReasLib.Analysis.SpecificLimits.GeometricSeries
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Centered real power series

`FormalPowerSeriesCenteredAt` packages the coefficients of a real series at
a fixed center and takes its convergence radius from the corresponding scalar
formal multilinear series. The series converges absolutely inside the radius
and diverges outside it. The module also gives a root-limsup criterion for
the convergence region and Abel limits at endpoints where the series is summable.

The partial sums converge uniformly on smaller closed intervals. The module
proves termwise differentiation and integration, compares the radii of the
derived and integrated series with that of the original, and gives coefficient
bounds for changes of center. Addition, scalar multiplication, and Cauchy
products agree with the corresponding operations on sums inside a common
convergence interval.
-/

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
    simpa [p, r, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using! hsNorm
  have hleRadius : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm (r := r) hsRadius
  have hcoer : ENNReal.ofReal |x - a| = (r : ENNReal) := by
    simpa [r] using! (ENNReal.ofReal_eq_coe_nnreal hAbsNonneg)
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
      simpa [r] using! (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (x - a)))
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
      simpa [p, r, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using! hsNorm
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
  exact fderiv_apply_one_eq_deriv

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
    simpa [p] using! hRpos
  have hShifted : HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
    simpa [zero_add] using (p.hasFPowerSeriesOnBall hpPos).comp_sub a
  have hDiffOnBall : DifferentiableOn ℝ (fun x : ℝ => p.sum (x - a)) (Metric.eball a p.radius) :=
    hShifted.differentiableOn
  have hRewriteP : (fun x : ℝ => p.sum (x - a)) = (fun x => ∑' n, f.coeff n * (x - a) ^ n) := by
    funext x
    exact FormalPowerSeriesCenteredAt.sum_eq f x
  have hBallEq : Metric.eball a p.radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
    simpa [p] using!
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

/-- If a real power series is summable on a centered open interval, the sums of
the absolute factorial-weighted rows for its shift to the center of a contained
interval of radius `s` are bounded by `C * (s - ε)⁻¹ ^ m` for one `C > 0` and
all orders `m`, whenever `0 < ε < s`. -/
theorem tsum_abs_shifted_coeff_le_of_subradius
    (a : ℝ)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo (a - r) (a + r),
        Summable (fun n : ℕ => c n * (x - a) ^ n))
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo (a - r) (a + r))
    (ε : ℝ) (hε0 : 0 < ε) (hεs : ε < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∑' n : ℕ,
        |((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - a) ^ n * c (n + m)|) ≤ C * ((s - ε)⁻¹) ^ m := by
  have hCenter :=
    Real.center_distance_le_sub_of_Ioo_subset a b r s hs hsub
  have hDistLe : |b - a| ≤ r - s := by
    simpa [abs_sub_comm] using hCenter.1
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := by
    dsimp [δ]
    linarith
  have hδs : δ < s := by
    dsimp [δ]
    linarith
  have hs_le_r : s ≤ r := by
    linarith [hDistLe, abs_nonneg (b - a)]
  have hδr : δ < r := lt_of_lt_of_le hδs hs_le_r
  have hρ0 : 0 < r - δ := sub_pos.mpr hδr
  let ρ : ℝ := r - δ
  let x : ℝ := |b - a|
  have hxnonneg : 0 ≤ x := by
    simp [x]
  have hxle : x ≤ r - s := by
    simpa [x] using hDistLe
  have hxltρ : x < ρ := by
    have hrs : r - s < r - δ := by
      linarith [hδs]
    exact lt_of_le_of_lt (by simpa [x] using hDistLe) (by simpa [ρ] using hrs)
  have hρpos : 0 < ρ := by
    simpa [ρ] using hρ0
  have hxAbs : |x| < ρ := by
    simpa [abs_of_nonneg hxnonneg] using hxltρ
  have hsε0 : 0 < s - ε := sub_pos.mpr hεs
  have hGap : s - ε ≤ ρ - x := by
    have hFirst : s - ε ≤ s - δ := by
      dsimp [δ]
      linarith
    have hSecond : s - δ ≤ ρ - x := by
      dsimp [ρ]
      linarith [hxle]
    exact le_trans hFirst hSecond
  obtain ⟨K, hK0, hKbound⟩ :=
    powerSeries_coeff_le_of_subradius a hr c hsummable δ hδ0 hδr
  have hAbsSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            |((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - a) ^ n * c (n + m)|) :=
    summable_abs_shifted_coeff_of_Ioo_subset
      a hr c hsummable hs hsub
  refine ⟨K * ρ * (s - ε)⁻¹, ?_, ?_⟩
  · exact mul_pos (mul_pos hK0 hρpos) (inv_pos.mpr hsε0)
  · intro m
    let term : ℕ → ℝ :=
      fun n =>
        ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - a) ^ n * c (n + m)
    let major : ℕ → ℝ :=
      fun n =>
        ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (ρ⁻¹) ^ (n + m)
    have hMajorNonneg : ∀ n : ℕ, 0 ≤ major n := by
      intro n
      dsimp [major]
      positivity
    have hScaled :=
      scaledGeometricSeries_tsum_and_summable_abs
        ρ x m hρpos hxAbs
    have hMajorSummable : Summable major := by
      have hSummableAbs : Summable (fun n : ℕ => |major n|) := by
        simpa [major] using hScaled.2
      have hAbsEq : (fun n : ℕ => |major n|) = major := by
        funext n
        exact abs_of_nonneg (hMajorNonneg n)
      rw [hAbsEq] at hSummableAbs
      exact hSummableAbs
    have hPointwise : ∀ n : ℕ, |term n| ≤ K * major n := by
      intro n
      have hCoeff : |c (n + m)| ≤ K * (ρ⁻¹) ^ (n + m) := by
        simpa [ρ] using hKbound (n + m)
      have hRatioNonneg :
          0 ≤
            ((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) := by
        positivity
      have hAbsMain :
          |((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              (b - a) ^ n| =
            ((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) * x ^ n := by
        rw [abs_mul, abs_of_nonneg hRatioNonneg, abs_pow]
      calc
        |term n|
            =
              |((Nat.factorial (n + m) : ℝ) /
                    ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                  (b - a) ^ n| * |c (n + m)| := by
                dsimp [term]
                rw [abs_mul]
        _ ≤
              |((Nat.factorial (n + m) : ℝ) /
                    ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                  (b - a) ^ n| * (K * (ρ⁻¹) ^ (n + m)) := by
              exact mul_le_mul_of_nonneg_left hCoeff (abs_nonneg _)
        _ = K *
              (((Nat.factorial (n + m) : ℝ) /
                    ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                  x ^ n * (ρ⁻¹) ^ (n + m)) := by
              rw [hAbsMain]
              ring
        _ = K * major n := by
              rfl
    have hTermAbsSummable : Summable (fun n : ℕ => |term n|) := by
      simpa [term, mul_assoc] using hAbsSummable m
    have hMajorScaledSummable : Summable (fun n : ℕ => K * major n) :=
      hMajorSummable.mul_left K
    have hTsumBound : (∑' n : ℕ, |term n|) ≤ ∑' n : ℕ, K * major n := by
      exact Summable.tsum_le_tsum hPointwise hTermAbsSummable hMajorScaledSummable
    have hMajorClosed :
        (∑' n : ℕ, major n) = ρ / (ρ - x) ^ (m + 1) := by
      simpa [major] using hScaled.1.symm
    have hGapPos : 0 < ρ - x := sub_pos.mpr hxltρ
    have hInvCompare : (ρ - x)⁻¹ ≤ (s - ε)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hsε0 hGap
    have hPowCompare :
        ((ρ - x)⁻¹) ^ (m + 1) ≤ ((s - ε)⁻¹) ^ (m + 1) := by
      exact pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hGapPos)) hInvCompare (m + 1)
    have hKρNonneg : 0 ≤ K * ρ := mul_nonneg (le_of_lt hK0) (le_of_lt hρpos)
    calc
      (∑' n : ℕ, |term n|) ≤ ∑' n : ℕ, K * major n := hTsumBound
      _ = K * (∑' n : ℕ, major n) := by rw [tsum_mul_left]
      _ = K * (ρ / (ρ - x) ^ (m + 1)) := by rw [hMajorClosed]
      _ = (K * ρ) * ((ρ - x)⁻¹) ^ (m + 1) := by
            simp [div_eq_mul_inv, mul_assoc, inv_pow]
      _ ≤ (K * ρ) * ((s - ε)⁻¹) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hPowCompare hKρNonneg
      _ = K * ρ * (s - ε)⁻¹ * ((s - ε)⁻¹) ^ m := by
            rw [pow_succ]
            ring

end ReasLib

open scoped BigOperators Topology

namespace Real

/-- For every nonzero real `x`, the series with terms `(n + 1)^(n + 1) * x^(n + 1)`
is not summable. -/
lemma power_series_nn_pow_diverges {x : ℝ} (hx : x ≠ 0) :
    ¬ Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (n + 1)) * x ^ (n + 1)) := by
  classical
  set a : ℕ → ℝ := fun n => ((n + 1 : ℝ) ^ (n + 1)) * x ^ (n + 1)
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have habs_simp :
      ∀ n : ℕ, |a n| = ((n + 1 : ℝ) * |x|) ^ (n + 1) := by
    intro n
    unfold a
    have hpos : 0 ≤ (n + 1 : ℝ) := by nlinarith
    have hpow_nonneg : 0 ≤ (n + 1 : ℝ) ^ (n + 1) := pow_nonneg hpos _
    calc
      |((n + 1 : ℝ) ^ (n + 1) * x ^ (n + 1))|
          = |(n + 1 : ℝ) ^ (n + 1)| * |x ^ (n + 1)| := by
              simp [abs_mul]
      _ = (n + 1 : ℝ) ^ (n + 1) * |x| ^ (n + 1) := by
              simp [abs_pow, abs_of_nonneg hpow_nonneg]
      _ = ((n + 1 : ℝ) * |x|) ^ (n + 1) := by
              simp [mul_pow]
  have hbase_gt :
      ∀ᶠ n : ℕ in Filter.atTop, 1 < (n + 1 : ℝ) * |x| := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hxpos : 0 < |x| := abs_pos.mpr hx
    have hN' : (1 : ℝ) < (N : ℝ) * |x| := by
      have hmul : (1 / |x|) * |x| < (N : ℝ) * |x| := by
        have hpos : 0 < |x| := abs_pos.mpr hx
        have h := mul_lt_mul_of_pos_right hN hpos
        simpa using h
      have hleft : (1 / |x|) * |x| = (1 : ℝ) := by
        have hxne : |x| ≠ 0 := by exact ne_of_gt hxpos
        field_simp [hxne]
      linarith
    have hmono : (N : ℝ) * |x| ≤ (n + 1 : ℝ) * |x| := by
      have hNat_nat : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hNat : (N : ℝ) ≤ n + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hNat (abs_nonneg x)
    exact lt_of_lt_of_le hN' hmono
  have hbig :
      ∀ᶠ n in Filter.atTop, (1 : ℝ) < |a n| := by
    refine hbase_gt.mono ?_
    intro n hn
    have hpos_base : 0 < (n + 1 : ℝ) * |x| := by nlinarith
    have hpow_ge_one :
        (1 : ℝ) ≤ ((n + 1 : ℝ) * |x|) ^ n :=
      one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ (n + 1 : ℝ) * |x|)
    have hpow :
        (1 : ℝ) < ((n + 1 : ℝ) * |x|) ^ (n + 1) := by
      have hmul :
          ((n + 1 : ℝ) * |x|) ^ n <
            ((n + 1 : ℝ) * |x|) ^ n * ((n + 1 : ℝ) * |x|) := by
        have h :=
          mul_lt_mul_of_pos_right hn (pow_pos hpos_base n)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have hmul' :
          ((n + 1 : ℝ) * |x|) ^ n < ((n + 1 : ℝ) * |x|) ^ (n + 1) := by
        simpa [pow_succ, mul_comm] using hmul
      exact lt_of_le_of_lt hpow_ge_one hmul'
    simpa [habs_simp n] using hpow
  have h_not_tendsto_zero : ¬ Filter.Tendsto a Filter.atTop (𝓝 (0 : ℝ)) := by
    intro hlim
    have hsmall : ∀ᶠ n in Filter.atTop, |a n| < (1 : ℝ) := by
      have hpos : (0 : ℝ) < (1 : ℝ) := by norm_num
      have hmem : {y : ℝ | dist y 0 < 1} ∈ 𝓝 (0 : ℝ) := by
        simpa [Metric.ball, Real.dist_eq] using (Metric.ball_mem_nhds (0 : ℝ) hpos)
      have h := (Filter.tendsto_def.1 hlim) {y : ℝ | dist y 0 < 1} hmem
      have h' : ∀ᶠ n in Filter.atTop, dist (a n) 0 < 1 := by
        simpa using h
      refine h'.mono ?_
      intro n hn
      simpa [Real.dist_eq] using hn
    rcases (Filter.eventually_atTop.1 hbig) with ⟨N1, hN1⟩
    rcases (Filter.eventually_atTop.1 hsmall) with ⟨N2, hN2⟩
    have hgt := hN1 (Nat.max N1 N2) (Nat.le_max_left _ _)
    have hlt := hN2 (Nat.max N1 N2) (Nat.le_max_right _ _)
    have : (1 : ℝ) < (1 : ℝ) := lt_trans hgt hlt
    linarith
  intro hsum
  exact h_not_tendsto_zero (hsum.tendsto_atTop_zero)

/-- Multiplication of real coefficients by `c^n`, for nonnegative `c`, multiplies
the ENNReal limsup of their norms raised to `1 / (n + 1)` by `c`. -/
lemma limsup_mul_const_rpow {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
        Filter.atTop =
      ENNReal.ofReal c *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  by_cases hc0 : c = 0
  · have hzero :
        ∀ᶠ n in Filter.atTop,
          ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))) = 0 := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨1, ?_⟩
      intro n hn
      cases n with
      | zero =>
          cases (Nat.not_succ_le_zero _ hn)
      | succ n =>
          have hbase : ‖u (Nat.succ n)‖ * c ^ (Nat.succ n) = 0 := by
            simp [hc0]
          have hne : (1 / ((Nat.succ n) + 1 : ℝ)) ≠ 0 := by
            exact one_div_ne_zero (by nlinarith : (Nat.succ n + 1 : ℝ) ≠ 0)
          have hzero :
              Real.rpow (‖u (Nat.succ n)‖ * c ^ (Nat.succ n))
                  (1 / ((Nat.succ n) + 1 : ℝ)) = 0 := by
            rw [hbase]
            rw [Real.rpow_eq_pow]
            exact Real.zero_rpow hne
          exact (ENNReal.ofReal_eq_zero).2 (le_of_eq hzero)
    have hlim :
        Filter.Tendsto
          (fun n : ℕ =>
            ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
          Filter.atTop (𝓝 (0 : ENNReal)) := by
      refine (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ENNReal))
        Filter.atTop (𝓝 (0 : ENNReal))).congr' ?_
      exact hzero.mono (fun _ hn => hn.symm)
    have hlimsup :
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
          Filter.atTop = (0 : ENNReal) :=
      Filter.Tendsto.limsup_eq hlim
    simpa [hc0, Real.norm_eq_abs] using hlimsup
  · let a : ℕ → ENNReal :=
      fun n => ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))
    let b : ℕ → ENNReal :=
      fun n => ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))
    have hrewrite :
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ)))) =
        fun n : ℕ => b n * a n := by
      funext n
      have hmul :
        Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ)) =
          Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)) *
            Real.rpow (c ^ n) (1 / (n + 1 : ℝ)) := by
        simpa using
          (Real.mul_rpow (x := ‖u n‖) (y := c ^ n) (z := (1 / (n + 1 : ℝ)))
            (norm_nonneg _) (pow_nonneg hc _))
      have hnonneg : 0 ≤ Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc
      ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ)))
          = ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)) *
              Real.rpow (c ^ n) (1 / (n + 1 : ℝ))) := by
              simpa using congrArg ENNReal.ofReal hmul
      _ = ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ))) *
            ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ))) := by
              simpa using
                (ENNReal.ofReal_mul (p := Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))
                  (q := Real.rpow (c ^ n) (1 / (n + 1 : ℝ))) hnonneg)
    have hconst :
      Filter.Tendsto a Filter.atTop (𝓝 (ENNReal.ofReal c)) := by
      simpa [a] using (root_const_pow_tendsto_const (c := c) hc)
    have hlimsup_a : Filter.limsup a Filter.atTop = ENNReal.ofReal c :=
      (Filter.Tendsto.limsup_eq hconst)
    have hliminf_a : Filter.liminf a Filter.atTop = ENNReal.ofReal c :=
      (Filter.Tendsto.liminf_eq hconst)
    have hle :
      ENNReal.ofReal c * Filter.limsup b Filter.atTop ≤
        Filter.limsup (fun n => b n * a n) Filter.atTop := by
      have h := ENNReal.le_limsup_mul (u := b) (v := a) (f := Filter.atTop)
      simpa [hliminf_a, mul_comm, mul_left_comm, mul_assoc] using! h
    have hge : Filter.limsup (fun n => b n * a n) Filter.atTop ≤
        ENNReal.ofReal c * Filter.limsup b Filter.atTop := by
      have hne_top : Filter.limsup a Filter.atTop ≠ ⊤ := by
        intro htop
        rw [hlimsup_a] at htop
        exact (ENNReal.ofReal_ne_top (r := c)) htop
      have hne_zero : Filter.limsup a Filter.atTop ≠ 0 := by
        have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hcne : ENNReal.ofReal c ≠ 0 :=
          (ENNReal.ofReal_eq_zero).not.mpr (not_le_of_gt hcpos)
        simpa [hlimsup_a] using hcne
      have h := ENNReal.limsup_mul_le' (u := b) (v := a) (f := Filter.atTop)
        (h := Or.inr hne_top) (h' := Or.inr hne_zero)
      simpa [hlimsup_a, mul_comm, mul_left_comm, mul_assoc] using! h
    calc
      Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
          Filter.atTop
          = Filter.limsup (fun n => b n * a n) Filter.atTop := by
              simpa using congrArg (fun f => Filter.limsup f Filter.atTop) hrewrite
      _ = ENNReal.ofReal c * Filter.limsup b Filter.atTop := by
              exact le_antisymm hge hle
      _ =
        ENNReal.ofReal c *
          Filter.limsup (fun n : ℕ =>
            ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
              simp [b]

/-- The ENNReal limsup of the norms of centered monomial terms raised to
`1 / (n + 1)` equals the absolute displacement times the corresponding coefficient limsup. -/
lemma limsup_scaled_power_series {a : ℕ → ℝ} {x x0 : ℝ} :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal
        (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))) Filter.atTop =
      ENNReal.ofReal (|x - x0|) *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  have hnorm :
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))) =
        fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖a n‖ * |x - x0| ^ n) (1 / (n + 1 : ℝ))) := by
    funext n
    simp [Real.norm_eq_abs]
  simpa [hnorm] using
    (limsup_mul_const_rpow (u := a) (c := |x - x0|) (hc := abs_nonneg _))

/-- For a finite ENNReal coefficient-root limsup with exponent `1 / (n + 1)`, the
real limsup of the rooted centered terms is the real value of the scaled ENNReal limsup. -/
lemma limsup_scaled_real {a : ℕ → ℝ} {x x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R)
    (hfin : R ≠ ⊤) :
    Filter.limsup (fun n : ℕ =>
      Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ))) Filter.atTop =
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  have hR' :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (|a n|) (1 / (n + 1 : ℝ)))) Filter.atTop = R := by
    simpa [Real.norm_eq_abs, div_eq_mul_inv, Nat.cast_add] using hR
  have hRinv :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (|a n|) (((n : ℝ) + 1)⁻¹))) Filter.atTop = R := by
    simpa [div_eq_mul_inv, Nat.cast_add] using hR'
  let u : ℕ → ENNReal := fun n =>
    ENNReal.ofReal (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))
  let S : ENNReal := ENNReal.ofReal (|x - x0|) * R
  have hlimsup_u' :
      Filter.limsup u Filter.atTop =
        ENNReal.ofReal (|x - x0|) *
          Filter.limsup (fun n : ℕ =>
            ENNReal.ofReal (Real.rpow (|a n|) (1 / (n + 1 : ℝ)))) Filter.atTop := by
    simpa [u, Real.norm_eq_abs, div_eq_mul_inv, Nat.cast_add, -Real.rpow_eq_pow] using
      (limsup_scaled_power_series (a := a) (x := x) (x0 := x0))
  have hlimsup_uR : Filter.limsup u Filter.atTop = ENNReal.ofReal (|x - x0|) * R := by
    simpa [hRinv, -Real.rpow_eq_pow] using hlimsup_u'
  have hlimsup_u : Filter.limsup u Filter.atTop = S := by
    simpa [S] using hlimsup_uR
  have hS_ne_top : S ≠ ⊤ := by
    simpa [S] using (ENNReal.mul_ne_top (by simp) hfin)
  have hbounded_u : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  have hS1_ne_top : S + 1 ≠ ⊤ := by
    exact (ENNReal.add_ne_top.2 ⟨hS_ne_top, by simp⟩)
  have hSlt : S < S + 1 := by
    have hto :
        ENNReal.toReal S < ENNReal.toReal (S + 1) := by
      have htoReal_add :
          ENNReal.toReal (S + 1) = ENNReal.toReal S + 1 := by
        simpa using! (ENNReal.toReal_add hS_ne_top (by simp))
      rw [htoReal_add]
      linarith
    exact (ENNReal.toReal_lt_toReal hS_ne_top hS1_ne_top).1 hto
  have hlt : Filter.limsup u Filter.atTop < S + 1 := by
    simpa [hlimsup_u] using hSlt
  have hle : ∀ᶠ n in Filter.atTop, u n ≤ S + 1 := by
    have hlt_ev := Filter.eventually_lt_of_limsup_lt hlt hbounded_u
    exact hlt_ev.mono (fun _ hn => le_of_lt hn)
  have htoReal :
      Filter.limsup (fun n => (u n).toReal) Filter.atTop =
        ENNReal.toReal S := by
    simpa [hlimsup_u, S] using
      (ENNReal.limsup_toReal_eq (f := Filter.atTop) (u := u) (b := S + 1) hS1_ne_top hle)
  have htoReal' :
      Filter.limsup (fun n =>
        Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ))) Filter.atTop =
        ENNReal.toReal S := by
    have hpoint :
        (fun n => (u n).toReal) =
          fun n => Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)) := by
      funext n
      have hnonneg :
          0 ≤ Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      dsimp [u]
      simpa using (ENNReal.toReal_ofReal hnonneg)
    simpa [hpoint] using htoReal
  simpa [S] using htoReal'

private lemma abs_mul_toReal_lt_one {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : |x - x0| < (ENNReal.toReal R)⁻¹) :
    ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) < 1 := by
  have hne : ENNReal.toReal R ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨hpos, hfin⟩
  have hRpos : 0 < ENNReal.toReal R := by
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  have hmul : |x - x0| * ENNReal.toReal R < 1 := by
    have hmul' := mul_lt_mul_of_pos_right hx hRpos
    simpa [inv_mul_cancel₀ hne] using hmul'
  have htoReal :
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) =
        |x - x0| * ENNReal.toReal R := by
    simp [abs_nonneg]
  simpa [htoReal] using hmul

private lemma abs_mul_toReal_gt_one {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : (ENNReal.toReal R)⁻¹ < |x - x0|) :
    (1 : ℝ) < ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  have hne : ENNReal.toReal R ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨hpos, hfin⟩
  have hRpos : 0 < ENNReal.toReal R := by
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  have hmul : (1 : ℝ) < |x - x0| * ENNReal.toReal R := by
    have hmul' := mul_lt_mul_of_pos_right hx hRpos
    simpa [inv_mul_cancel₀ hne] using hmul'
  have htoReal :
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) =
        |x - x0| * ENNReal.toReal R := by
    simp [abs_nonneg]
  simpa [htoReal] using hmul

/-- The ENNReal limsup of coefficient norms raised to `1 / (n + 1)` determines
absolute convergence inside its reciprocal and nonsummability outside it. An infinite
limsup gives nonsummability away from the center; a zero limsup gives absolute convergence
everywhere. -/
theorem power_series_radius_by_limsup {a : ℕ → ℝ} {x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R) :
    (R = ⊤ →
      ∀ x : ℝ, x ≠ x0 → ¬ Summable fun n : ℕ => a n * (x - x0) ^ n) ∧
    (R = 0 →
      ∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
    (R ≠ 0 → R ≠ ⊤ →
      let ρ : ℝ := (ENNReal.toReal R)⁻¹;
      (∀ x : ℝ, |x - x0| < ρ →
        Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
      (∀ x : ℝ, ρ < |x - x0| →
        ¬ Summable fun n : ℕ => a n * (x - x0) ^ n)) := by
  classical
  let seq : ℝ → ℕ → ℝ := fun x n =>
    match n with
    | 0 => 0
    | n + 1 => a n * (x - x0) ^ n
  have hR' :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (|a n|) (1 / (n + 1 : ℝ)))) Filter.atTop = R := by
    simpa [Real.norm_eq_abs, div_eq_mul_inv, Nat.cast_add] using hR
  have hRinv :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (|a n|) (((n : ℝ) + 1)⁻¹))) Filter.atTop = R := by
    simpa [div_eq_mul_inv, Nat.cast_add] using hR'
  have hbounded (x : ℝ) (hfin : R ≠ ⊤) :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ =>
          Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) := by
    let u : ℕ → ENNReal := fun n =>
      ENNReal.ofReal (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))
    let S : ENNReal := ENNReal.ofReal (|x - x0|) * R
    have hlimsup_u' :
        Filter.limsup u Filter.atTop =
          ENNReal.ofReal (|x - x0|) *
            Filter.limsup (fun n : ℕ =>
              ENNReal.ofReal (Real.rpow (|a n|) (1 / (n + 1 : ℝ)))) Filter.atTop := by
      simpa [u, Real.norm_eq_abs, div_eq_mul_inv, Nat.cast_add, -Real.rpow_eq_pow] using
        (limsup_scaled_power_series (a := a) (x := x) (x0 := x0))
    have hlimsup_uR : Filter.limsup u Filter.atTop = ENNReal.ofReal (|x - x0|) * R := by
      simpa [hRinv, -Real.rpow_eq_pow] using hlimsup_u'
    have hlimsup_u : Filter.limsup u Filter.atTop = S := by
      simpa [S] using hlimsup_uR
    have hS_ne_top : S ≠ ⊤ := by
      simpa [S] using (ENNReal.mul_ne_top (by simp) hfin)
    have hbounded_u : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
      refine ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
    have hS1_ne_top : S + 1 ≠ ⊤ := by
      exact (ENNReal.add_ne_top.2 ⟨hS_ne_top, by simp⟩)
    have hSlt : S < S + 1 := by
      have hto :
          ENNReal.toReal S < ENNReal.toReal (S + 1) := by
        have htoReal_add :
            ENNReal.toReal (S + 1) = ENNReal.toReal S + 1 := by
          simpa using! (ENNReal.toReal_add hS_ne_top (by simp))
        rw [htoReal_add]
        linarith
      exact (ENNReal.toReal_lt_toReal hS_ne_top hS1_ne_top).1 hto
    have hlt : Filter.limsup u Filter.atTop < S + 1 := by
      simpa [hlimsup_u] using hSlt
    have hle : ∀ᶠ n in Filter.atTop, u n ≤ S + 1 := by
      have hlt_ev := Filter.eventually_lt_of_limsup_lt hlt hbounded_u
      exact hlt_ev.mono (fun _ hn => le_of_lt hn)
    refine ⟨ENNReal.toReal (S + 1), ?_⟩
    refine hle.mono ?_
    intro n hn
    have hne_top : u n ≠ ⊤ := by simp [u]
    have hle_real : (u n).toReal ≤ (S + 1).toReal :=
      (ENNReal.toReal_le_toReal hne_top hS1_ne_top).2 hn
    have hnonneg_abs :
        0 ≤ (|a n * (x - x0) ^ n|) ^ (1 / (n + 1 : ℝ)) :=
      Real.rpow_nonneg (abs_nonneg _) _
    have hle_real' :
        (|a n * (x - x0) ^ n|) ^ (1 / (n + 1 : ℝ)) ≤ (S + 1).toReal := by
      have hle_real' := hle_real
      dsimp [u] at hle_real'
      rw [ENNReal.toReal_ofReal hnonneg_abs] at hle_real'
      exact hle_real'
    simpa [seq, Real.norm_eq_abs] using hle_real'
  refine ⟨?_, ?_, ?_⟩
  · intro hRtop x hx
    have hxpos : 0 < |x - x0| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hxne : ENNReal.ofReal (|x - x0|) ≠ 0 :=
      (ENNReal.ofReal_eq_zero).not.mpr (not_le_of_gt hxpos)
    let u : ℕ → ENNReal := fun n =>
      ENNReal.ofReal (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))
    have hlimsup_u :
        Filter.limsup u Filter.atTop = ⊤ := by
      have hlimsup' :
          Filter.limsup u Filter.atTop =
            ENNReal.ofReal (|x - x0|) *
              Filter.limsup (fun n : ℕ =>
                ENNReal.ofReal (Real.rpow (|a n|) (1 / (n + 1 : ℝ)))) Filter.atTop := by
        simpa [u, Real.norm_eq_abs, div_eq_mul_inv, Nat.cast_add, -Real.rpow_eq_pow] using
          (limsup_scaled_power_series (a := a) (x := x) (x0 := x0))
      have hlimsup'' :
          Filter.limsup u Filter.atTop = ENNReal.ofReal (|x - x0|) * R := by
        simpa [hRinv, -Real.rpow_eq_pow] using hlimsup'
      simpa [hRtop, ENNReal.mul_top hxne] using hlimsup''
    have hfreq :
        ∃ᶠ n in Filter.atTop,
          1 < Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)) := by
      have hlt : (ENNReal.ofReal (1 : ℝ)) < Filter.limsup u Filter.atTop := by
        simp [hlimsup_u]
      have hfreq' :
          ∃ᶠ n in Filter.atTop, ENNReal.ofReal (1 : ℝ) < u n :=
        Filter.frequently_lt_of_lt_limsup (u := u) (f := Filter.atTop)
          (hu := Filter.isCoboundedUnder_le_of_le Filter.atTop
            (f := u) (x := 0) (by intro n; exact bot_le)) hlt
      refine hfreq'.mono ?_
      intro n hn
      exact (ENNReal.ofReal_lt_ofReal_iff').1 hn |>.1
    have hfreq_norm :
        ∃ᶠ n in Filter.atTop, (1 : ℝ) < ‖a n * (x - x0) ^ n‖ := by
      refine hfreq.mono ?_
      intro n hn
      have hpow :
          (1 : ℝ) ^ (n + 1) < ‖a n * (x - x0) ^ n‖ := by
        have h' :
            Real.rpow (‖a n * (x - x0) ^ n‖) (1 / ((n + 1 : ℕ) : ℝ)) > 1 := by
          simpa using hn
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        simpa only [Real.rpow_natCast] using
          (Real.lt_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 1)
            (norm_nonneg _) hn_pos).mp (by simpa only [one_div] using! h')
      simpa using hpow
    intro hsum
    have hlim :
        Filter.Tendsto (fun n : ℕ => a n * (x - x0) ^ n) Filter.atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hsmall :
        ∀ᶠ n in Filter.atTop, ‖a n * (x - x0) ^ n‖ < 1 := by
      have hsmall' :
          ∀ᶠ n in Filter.atTop, |a n * (x - x0) ^ n| < 1 :=
        by
          simpa using hlim.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1)
      simpa [Real.norm_eq_abs] using hsmall'
    have hcontr : ∃ᶠ n : ℕ in Filter.atTop, False := by
      refine (hfreq_norm.and_eventually hsmall).mono ?_
      intro n hn
      exact (not_lt_of_ge (le_of_lt hn.1)) hn.2
    exact (Filter.frequently_false Filter.atTop) hcontr
  · intro hRzero x
    have hlimsup_real :
        Filter.limsup (fun n : ℕ =>
          Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) Filter.atTop = 0 := by
      have hlim :=
        limsup_scaled_real (a := a) (x := x) (x0 := x0) (R := R) hR (by
          simp [hRzero])
      simpa [seq, Real.norm_eq_abs, hRzero] using hlim
    have hbounded' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) :=
      hbounded x (by simp [hRzero])
    have hsum :
        Summable (fun n : ℕ => ‖seq x (n + 1)‖) := by
      refine root_test_abs_converges (x := seq x) (L := 0) ?_ ?_ hbounded'
      · simpa using hlimsup_real
      · norm_num
    simpa [seq] using hsum
  · intro hRpos hRtop
    let ρ : ℝ := (ENNReal.toReal R)⁻¹
    refine ⟨?_, ?_⟩
    · intro x hx
      have hlimsup_real :
          Filter.limsup (fun n : ℕ =>
            Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) Filter.atTop =
            ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
        have hlim :=
          limsup_scaled_real (a := a) (x := x) (x0 := x0) (R := R) hR hRtop
        simpa [seq, Real.norm_eq_abs] using hlim
      have hbounded' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun n : ℕ => Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) :=
        hbounded x hRtop
      have hlt :
          ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) < 1 := by
        have hx' : |x - x0| < (ENNReal.toReal R)⁻¹ := by
          simpa [ρ] using hx
        exact abs_mul_toReal_lt_one (R := R) (x := x) (x0 := x0) hRpos hRtop hx'
      have hsum :
          Summable (fun n : ℕ => ‖seq x (n + 1)‖) := by
        refine root_test_abs_converges (x := seq x)
          (L := ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R)) ?_ hlt hbounded'
        simpa using hlimsup_real
      simpa [seq] using hsum
    · intro x hx
      have hlimsup_real :
          Filter.limsup (fun n : ℕ =>
            Real.rpow (|seq x (n + 1)|) (1 / (n + 1 : ℝ))) Filter.atTop =
            ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
        have hlim :=
          limsup_scaled_real (a := a) (x := x) (x0 := x0) (R := R) hR hRtop
        simpa [seq, Real.norm_eq_abs] using hlim
      have hgt :
          (1 : ℝ) < ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
        have hx' : (ENNReal.toReal R)⁻¹ < |x - x0| := by
          simpa [ρ] using hx
        exact abs_mul_toReal_gt_one (R := R) (x := x) (x0 := x0) hRpos hRtop hx'
      have hnot :
          ¬ Summable (fun n : ℕ => seq x (n + 1)) := by
        refine root_test_diverges (x := seq x)
          (L := ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R)) ?_ hgt
        simpa using hlimsup_real
      simpa [seq] using hnot

/-- A real power series summable at some point either converges absolutely everywhere
or has a nonnegative radius with absolute convergence strictly inside and nonsummability
strictly outside. -/
theorem power_series_real_radius {a : ℕ → ℝ} {x0 : ℝ}
    (hconv : ∃ x : ℝ, Summable fun n : ℕ => a n * (x - x0) ^ n) :
    (∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∨
      ∃ ρ : ℝ,
        0 ≤ ρ ∧
          (∀ x : ℝ, |x - x0| < ρ →
            Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
          (∀ x : ℝ, ρ < |x - x0| →
            ¬ Summable fun n : ℕ => a n * (x - x0) ^ n) := by
  classical
  have _ := hconv
  let R : ENNReal :=
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop
  have hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R := rfl
  rcases power_series_radius_by_limsup (a := a) (x0 := x0) (R := R) hR with
    ⟨h_top, h_zero, h_pos⟩
  by_cases hRtop : R = ⊤
  · right
    refine ⟨0, le_of_eq rfl, ?_, ?_⟩
    · intro x hx
      have : False := (not_lt.mpr (abs_nonneg _)) hx
      exact this.elim
    · intro x hx
      have hx_ne' : |x - x0| ≠ 0 := ne_of_gt hx
      have hx_ne : x ≠ x0 := by
        intro hx_eq
        apply hx_ne'
        simp [hx_eq]
      exact h_top hRtop x hx_ne
  · by_cases hRzero : R = 0
    · left
      intro x
      exact h_zero hRzero x
    · right
      have h := h_pos hRzero hRtop
      rcases h with ⟨hconv', hdiv⟩
      set ρ : ℝ := (ENNReal.toReal R)⁻¹
      have hρ_nonneg : 0 ≤ ρ := by
        have hnonneg : 0 ≤ ENNReal.toReal R := ENNReal.toReal_nonneg
        exact inv_nonneg.mpr hnonneg
      refine ⟨ρ, hρ_nonneg, ?_, ?_⟩
      · intro x hx
        have hx' : |x - x0| < ρ := hx
        have hres := hconv' x
        have hsum := hres (by simpa [ρ] using hx')
        simpa [ρ] using hsum
      · intro x hx
        have hres := hdiv x
        have hsum := hres (by simpa [ρ] using hx)
        simpa [ρ] using hsum

/-- Real power series summable throughout a common positive-radius interval satisfy
termwise addition, scalar reassociation, and the Cauchy-product identity inside that interval. -/
theorem power_series_algebra
    {a b : ℕ → ℝ} {x x0 ρ α : ℝ}
    (hρ : 0 < ρ)
    (ha : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => a n * (x - x0) ^ n)
    (hb : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => b n * (x - x0) ^ n)
    (hx : |x - x0| < ρ) :
    (tsum (fun n : ℕ => a n * (x - x0) ^ n) +
        tsum (fun n : ℕ => b n * (x - x0) ^ n) =
      tsum (fun n : ℕ => (a n + b n) * (x - x0) ^ n)) ∧
    (tsum (fun n : ℕ => α * a n * (x - x0) ^ n) =
      tsum (fun n : ℕ => α * (a n * (x - x0) ^ n))) ∧
    (let c : ℕ → ℝ := fun n =>
        (Finset.range (n + 1)).sum fun i => a i * b (n - i);
      tsum (fun n : ℕ => a n * (x - x0) ^ n) *
          tsum (fun n : ℕ => b n * (x - x0) ^ n) =
        tsum (fun n : ℕ => c n * (x - x0) ^ n)) := by
  classical
  have ha_sum : Summable (fun n : ℕ => a n * (x - x0) ^ n) := ha x hx
  have hb_sum : Summable (fun n : ℕ => b n * (x - x0) ^ n) := hb x hx
  have ha_abs :
      Summable (fun n : ℕ => ‖a n * (x - x0) ^ n‖) := by
    have hconv : ∃ y : ℝ, Summable fun n : ℕ => a n * (y - x0) ^ n := by
      refine ⟨x0, ?_⟩
      have hx0 : |x0 - x0| < ρ := by simpa using hρ
      simpa using ha x0 hx0
    rcases power_series_real_radius (a := a) (x0 := x0) hconv with
      h_abs | ⟨ρa, hρa_nonneg, hconv_abs, hdiv⟩
    · exact h_abs x
    · have hρ_le : ρ ≤ ρa := by
        by_contra hρ_lt
        have hρ_lt' : ρa < ρ := lt_of_not_ge hρ_lt
        obtain ⟨r, hr1, hr2⟩ := exists_between hρ_lt'
        have hrpos : 0 < r := lt_of_le_of_lt hρa_nonneg hr1
        let y : ℝ := x0 + r
        have hy : |y - x0| = r := by
          simp [y, abs_of_nonneg (le_of_lt hrpos)]
        have hsum_y : Summable (fun n : ℕ => a n * (y - x0) ^ n) := by
          have hy_lt : |y - x0| < ρ := by simpa [hy] using hr2
          simpa using ha y hy_lt
        have hnot_y : ¬ Summable (fun n : ℕ => a n * (y - x0) ^ n) := by
          have hy_gt : ρa < |y - x0| := by simpa [hy] using hr1
          exact hdiv y hy_gt
        exact hnot_y hsum_y
      have hx' : |x - x0| < ρa := lt_of_lt_of_le hx hρ_le
      exact hconv_abs x hx'
  have hb_abs :
      Summable (fun n : ℕ => ‖b n * (x - x0) ^ n‖) := by
    have hconv : ∃ y : ℝ, Summable fun n : ℕ => b n * (y - x0) ^ n := by
      refine ⟨x0, ?_⟩
      have hx0 : |x0 - x0| < ρ := by simpa using hρ
      simpa using hb x0 hx0
    rcases power_series_real_radius (a := b) (x0 := x0) hconv with
      h_abs | ⟨ρb, hρb_nonneg, hconv_abs, hdiv⟩
    · exact h_abs x
    · have hρ_le : ρ ≤ ρb := by
        by_contra hρ_lt
        have hρ_lt' : ρb < ρ := lt_of_not_ge hρ_lt
        obtain ⟨r, hr1, hr2⟩ := exists_between hρ_lt'
        have hrpos : 0 < r := lt_of_le_of_lt hρb_nonneg hr1
        let y : ℝ := x0 + r
        have hy : |y - x0| = r := by
          simp [y, abs_of_nonneg (le_of_lt hrpos)]
        have hsum_y : Summable (fun n : ℕ => b n * (y - x0) ^ n) := by
          have hy_lt : |y - x0| < ρ := by simpa [hy] using hr2
          simpa using hb y hy_lt
        have hnot_y : ¬ Summable (fun n : ℕ => b n * (y - x0) ^ n) := by
          have hy_gt : ρb < |y - x0| := by simpa [hy] using hr1
          exact hdiv y hy_gt
        exact hnot_y hsum_y
      have hx' : |x - x0| < ρb := lt_of_lt_of_le hx hρ_le
      exact hconv_abs x hx'
  refine ⟨?_, ?_, ?_⟩
  · simpa [add_mul] using (ha_sum.tsum_add hb_sum).symm
  · simp [mul_assoc]
  · let f : ℕ → ℝ := fun n => a n * (x - x0) ^ n
    let g : ℕ → ℝ := fun n => b n * (x - x0) ^ n
    let c : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sum fun i => a i * b (n - i)
    have hconv :=
      hasSum_sum_range_mul_of_summable_norm (f := f) (g := g) ha_abs hb_abs
    have hterm :
        ∀ n,
          (Finset.range (n + 1)).sum (fun i => f i * g (n - i)) =
            c n * (x - x0) ^ n := by
      intro n
      classical
      have hsum :
          (Finset.range (n + 1)).sum (fun i => f i * g (n - i)) =
            (Finset.range (n + 1)).sum
              (fun i => (x - x0) ^ n * (a i * b (n - i))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hpow :
            (x - x0) ^ i * (x - x0) ^ (n - i) = (x - x0) ^ n := by
          calc
            (x - x0) ^ i * (x - x0) ^ (n - i) =
                (x - x0) ^ (i + (n - i)) := by
                  simp [pow_add]
            _ = (x - x0) ^ n := by
                  simp [Nat.add_sub_cancel' hle]
        calc
          f i * g (n - i)
              = (a i * b (n - i)) * ((x - x0) ^ i * (x - x0) ^ (n - i)) := by
                simp [f, g, mul_left_comm, mul_assoc]
          _ = (a i * b (n - i)) * (x - x0) ^ n := by
                simp [hpow]
          _ = (x - x0) ^ n * (a i * b (n - i)) := by
                simp [mul_comm, mul_assoc]
      calc
        (Finset.range (n + 1)).sum (fun i => f i * g (n - i))
            = (Finset.range (n + 1)).sum
                (fun i => (x - x0) ^ n * (a i * b (n - i))) := hsum
        _ = (x - x0) ^ n * (Finset.range (n + 1)).sum (fun i => a i * b (n - i)) := by
              simp [Finset.mul_sum]
        _ = (x - x0) ^ n * c n := by
              simp [c]
        _ = c n * (x - x0) ^ n := by
              simp [mul_comm]
    have htsum :
        tsum (fun n : ℕ => c n * (x - x0) ^ n) =
          tsum f * tsum g := by
      simpa [f, g, c, hterm] using hconv.tsum_eq
    simpa [f, g, c] using htsum.symm

end Real


/-- The affine coordinate `(x - a) / R` approaches `1` from below at the right endpoint of a centered interval. -/
private lemma helperForTheorem_4_3_1_tendsto_affineToUnit_right {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (x - a) / R)
      (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => (x - a) / R)
      (Set.Ioo (a - R) (a + R)) (a + R) := by
    exact ((continuous_id.sub continuous_const).div_const R).continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ => (x - a) / R)
      (Set.Ioo (a - R) (a + R)) (Set.Iio 1) := by
    intro x hx
    have hxsub : x - a < R := by
      linarith [hx.2]
    exact (div_lt_iff₀ hRpos).2 (by simpa using hxsub)
  simpa [hRpos.ne'] using hcont.tendsto_nhdsWithin hmaps

/-- The affine coordinate `(a - x) / R` approaches `1` from below at the left endpoint of a centered interval. -/
private lemma helperForTheorem_4_3_1_tendsto_affineToUnit_left {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (a - x) / R)
      (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => (a - x) / R)
      (Set.Ioo (a - R) (a + R)) (a - R) := by
    exact ((continuous_const.sub continuous_id).div_const R).continuousWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ => (a - x) / R)
      (Set.Ioo (a - R) (a + R)) (Set.Iio 1) := by
    intro x hx
    have hxsub : a - x < R := by
      linarith [hx.1]
    exact (div_lt_iff₀ hRpos).2 (by simpa using hxsub)
  simpa [hRpos.ne'] using hcont.tendsto_nhdsWithin hmaps

/-- Rescaling a power-series monomial at the right endpoint preserves its value. -/
private lemma helperForTheorem_4_3_1_termRewrite_right {a R : ℝ}
    (hRpos : 0 < R) (f : FormalPowerSeriesCenteredAt a) (x : ℝ) (n : ℕ) :
    f.coeff n * R ^ n * (((x - a) / R) ^ n) = f.coeff n * (x - a) ^ n := by
  have hRne : R ≠ 0 := ne_of_gt hRpos
  calc
    f.coeff n * R ^ n * (((x - a) / R) ^ n)
        = f.coeff n * (R ^ n * (((x - a) / R) ^ n)) := by
          ring
    _ = f.coeff n * ((R * ((x - a) / R)) ^ n) := by
          rw [mul_pow]
    _ = f.coeff n * (x - a) ^ n := by
          congr 1
          field_simp [hRne]

/-- Rescaling a power-series monomial at the left endpoint preserves its value. -/
private lemma helperForTheorem_4_3_1_termRewrite_left {a R : ℝ}
    (hRpos : 0 < R) (f : FormalPowerSeriesCenteredAt a) (x : ℝ) (n : ℕ) :
    f.coeff n * (-R) ^ n * (((a - x) / R) ^ n) = f.coeff n * (x - a) ^ n := by
  have hRne : R ≠ 0 := ne_of_gt hRpos
  calc
    f.coeff n * (-R) ^ n * (((a - x) / R) ^ n)
        = f.coeff n * ((-R) ^ n * (((a - x) / R) ^ n)) := by
          ring
    _ = f.coeff n * (((-R) * ((a - x) / R)) ^ n) := by
          rw [mul_pow]
    _ = f.coeff n * ((-(a - x)) ^ n) := by
          congr 1
          field_simp [hRne]
    _ = f.coeff n * (x - a) ^ n := by
          congr 1
          ring

/-- Abel endpoint limits for a real power series centered at `a`, assuming positive radius and summability at both endpoints. -/
theorem FormalPowerSeriesCenteredAt.abel_theorem {a R : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < R)
    (hRadius : f.radiusOfConvergence = ENNReal.ofReal R) :
    (Summable (fun n : ℕ => f.coeff n * R ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n)
        (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, f.coeff n * R ^ n))) ∧
    (Summable (fun n : ℕ => f.coeff n * (-R) ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n)
        (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, f.coeff n * (-R) ^ n))) := by
  constructor
  · intro hSummableRight
    let d : ℕ → ℝ := fun n => f.coeff n * R ^ n
    have hd :
        Filter.Tendsto
          (fun n : ℕ => ∑ i ∈ Finset.range n, d i)
          Filter.atTop
          (nhds (∑' n : ℕ, d n)) :=
      hSummableRight.hasSum.tendsto_sum_nat
    have hAbel :
        Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, d n * y ^ n)
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∑' n : ℕ, d n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
    have hComp :
        Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, d n * (((x - a) / R) ^ n))
          (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
          (nhds (∑' n : ℕ, d n)) :=
      hAbel.comp (helperForTheorem_4_3_1_tendsto_affineToUnit_right (a := a) (R := R) hRpos)
    have hRewriteFun :
        (fun x : ℝ => ∑' n : ℕ, d n * (((x - a) / R) ^ n))
          = (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n) := by
      funext x
      apply tsum_congr
      intro n
      dsimp [d]
      exact helperForTheorem_4_3_1_termRewrite_right (a := a) (R := R) hRpos f x n
    simpa [d, hRewriteFun] using hComp
  · intro hSummableLeft
    let d : ℕ → ℝ := fun n => f.coeff n * (-R) ^ n
    have hd :
        Filter.Tendsto
          (fun n : ℕ => ∑ i ∈ Finset.range n, d i)
          Filter.atTop
          (nhds (∑' n : ℕ, d n)) :=
      hSummableLeft.hasSum.tendsto_sum_nat
    have hAbel :
        Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, d n * y ^ n)
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∑' n : ℕ, d n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
    have hComp :
        Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, d n * (((a - x) / R) ^ n))
          (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
          (nhds (∑' n : ℕ, d n)) :=
      hAbel.comp (helperForTheorem_4_3_1_tendsto_affineToUnit_left (a := a) (R := R) hRpos)
    have hRewriteFun :
        (fun x : ℝ => ∑' n : ℕ, d n * (((a - x) / R) ^ n))
          = (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n) := by
      funext x
      apply tsum_congr
      intro n
      dsimp [d]
      exact helperForTheorem_4_3_1_termRewrite_left (a := a) (R := R) hRpos f x n
    simpa [d, hRewriteFun] using hComp

section

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace Real

private lemma ofReal_abs_sub_lt_radius_of_summable_Ioo {a ρ x : ℝ}
    (p : FormalPowerSeriesCenteredAt a)
    (h : ∀ y ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable (fun n => p.coeff n * (y - a) ^ n))
    (hx : x ∈ Set.Ioo (a - ρ) (a + ρ)) :
    ENNReal.ofReal |x - a| < p.radiusOfConvergence := by
  obtain ⟨r, hxr, hrρ⟩ := exists_between (show |x - a| < ρ from
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hr : 0 < r := (abs_nonneg _).trans_lt hxr
  have hy : a + r ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have hle := p.ofReal_abs_sub_le_radius_of_summable (h _ hy)
  rw [add_sub_cancel_left, abs_of_pos hr] at hle
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hxr).trans_le hle

/-- A centered power series summable throughout a closed interval converges uniformly on each strictly smaller centered closed interval of positive radius. -/
theorem tendstoUniformlyOn_powerSeries_of_summable_Icc {a : ℝ} {c : ℕ → ℝ} {ρ r : ℝ}
    (hr : 0 < r) (hrρ : r < ρ)
    (hconv : ∀ x ∈ Set.Icc (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    TendstoUniformlyOn
      (fun N x => Finset.sum (Finset.range N) (fun n => c n * (x - a) ^ n))
      (fun x => tsum fun n => c n * (x - a) ^ n) atTop (Set.Icc (a - r) (a + r)) := by
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  have hρ : 0 < ρ := hr.trans hrρ
  have hy : a + ρ ∈ Set.Icc (a - ρ) (a + ρ) := ⟨by linarith, le_rfl⟩
  have hle := p.ofReal_abs_sub_le_radius_of_summable (hconv _ hy)
  rw [add_sub_cancel_left, abs_of_pos hρ] at hle
  exact (p.uniformly_converges_on_compact_subintervals hr
    (((ENNReal.ofReal_lt_ofReal_iff hρ).2 hrρ).trans_le hle)).1

/-- A centered power series summable throughout an open interval has a continuous sum there. -/
theorem continuousOn_tsum_powerSeries_of_summable_Ioo {a : ℝ} {c : ℕ → ℝ} {ρ : ℝ}
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ContinuousOn (fun x => tsum fun n => c n * (x - a) ^ n) (Set.Ioo (a - ρ) (a + ρ)) := by
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  intro x hx
  exact (p.continuousAt (ofReal_abs_sub_lt_radius_of_summable_Ioo p hconv hx)).continuousWithinAt

/-- The interval integral of the sum of a centered power series from its center equals the sum of the termwise primitives inside the given open interval of convergence. -/
theorem intervalIntegral_tsum_powerSeries_of_summable_Ioo {a ρ : ℝ} {c : ℕ → ℝ}
    (hρ : 0 < ρ)
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      (∫ t in a..x, tsum fun n => c n * (t - a) ^ n) =
        tsum fun n => (c n) / (Nat.succ n : ℝ) * (x - a) ^ (Nat.succ n) := by
  intro x hx
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  have ha : a ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have hpos : 0 < p.radiusOfConvergence := by
    simpa using ofReal_abs_sub_lt_radius_of_summable_Ioo p hconv ha
  have hsub : Set.uIcc a x ⊆
      {y : ℝ | ENNReal.ofReal |y - a| < p.radiusOfConvergence} := by
    intro y hy
    exact ofReal_abs_sub_lt_radius_of_summable_Ioo p hconv
      ⟨(lt_min ha.1 hx.1).trans_le hy.1, hy.2.trans_lt (max_lt ha.2 hx.2)⟩
  convert p.term_by_term_integration_of_power_series hpos hsub using 1
  apply tsum_congr
  intro n
  simp only [p, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private lemma scalar_derivSeries_apply {a : ℝ} (p : FormalPowerSeriesCenteredAt a)
    (x : ℝ) (n : ℕ) :
    ((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
      (FormalMultilinearSeries.ofScalars ℝ p.coeff).derivSeries n (fun _ => x - a) =
      (Nat.succ n : ℝ) * p.coeff (Nat.succ n) * (x - a) ^ n := by
  have hs := p.derivSeries_partialSum_eq
  have hn := congrFun (congrFun hs (n + 1)) x
  have hp := congrFun (congrFun hs n) x
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ] at hn
  simp only [FormalMultilinearSeries.partialSum] at hp
  rw [hp] at hn
  simpa only [Nat.cast_succ] using (add_left_cancel hn)

/-- Inside the given open interval of convergence, a centered power series is differentiable, and the shifted derivative series is summable and gives the derivative. -/
theorem deriv_tsum_powerSeries_of_summable_Ioo {a ρ : ℝ} {c : ℕ → ℝ}
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      DifferentiableAt ℝ (fun y : ℝ => tsum fun n => c n * (y - a) ^ n) x ∧
        deriv (fun y : ℝ => tsum fun n => c n * (y - a) ^ n) x =
          (tsum fun n => (Nat.succ n : ℝ) * c (Nat.succ n) * (x - a) ^ n) ∧
        Summable fun n => (Nat.succ n : ℝ) * c (Nat.succ n) * (x - a) ^ n := by
  intro x hx
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  let q := FormalMultilinearSeries.ofScalars ℝ p.coeff
  have hxR := ofReal_abs_sub_lt_radius_of_summable_Ioo p hconv hx
  have hpos : 0 < p.radiusOfConvergence := (bot_le : (0 : ENNReal) ≤ _).trans_lt hxR
  have hxB : x ∈ Metric.eball a q.radius := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, q,
      FormalPowerSeriesCenteredAt.radiusOfConvergence] using hxR
  have hq : HasFPowerSeriesOnBall (fun y => q.sum (y - a)) q a q.radius := by
    simpa [zero_add] using (q.hasFPowerSeriesOnBall hpos).comp_sub a
  have hdiff := (hq.analyticAt_of_mem hxB).differentiableAt
  have hs := (p.hasFPowerSeriesOnBall_deriv hpos).hasSum_sub hxB
  have hs' : HasSum (fun n => (Nat.succ n : ℝ) * c (Nat.succ n) * (x - a) ^ n)
      (deriv (fun y => q.sum (y - a)) x) := by
    simpa only [scalar_derivSeries_apply] using hs
  have hsum : (fun y => q.sum (y - a)) = fun y => ∑' n, c n * (y - a) ^ n :=
    funext p.sum_eq
  rw [hsum] at hdiff hs'
  exact ⟨hdiff, hs'.tsum_eq.symm, hs'.summable⟩

/-- The zero-constant termwise primitive of a centered power series has
convergence radius at least that of the original series. -/
theorem radiusOfConvergence_le_primitive {a : ℝ} (c : ℕ → ℝ) :
    (FormalPowerSeriesCenteredAt.mk (a := a) c).radiusOfConvergence ≤
      (FormalPowerSeriesCenteredAt.mk (a := a)
        (fun | 0 => 0 | n + 1 => c n / (Nat.succ n : ℝ))).radiusOfConvergence := by
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  let q : FormalPowerSeriesCenteredAt a := ⟨fun | 0 => 0 | n + 1 => c n / (Nat.succ n : ℝ)⟩
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hreal : ENNReal.ofReal |(a + (r : ℝ)) - a| = (r : ENNReal) := by
    simp [abs_of_nonneg r.coe_nonneg]
  have hs := p.converges_absolutely_inside_radius (x := a + (r : ℝ)) (hreal.symm ▸ hr)
  have hmajor : Summable (fun n => (r : ℝ) * |c n * (r : ℝ) ^ n|) := by
    simpa [p] using hs.mul_left (r : ℝ)
  have htail : Summable (fun n => |q.coeff (n + 1) * (r : ℝ) ^ (n + 1)|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hmajor
    intro n
    have hn : (1 : ℝ) ≤ (Nat.succ n : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    calc
      |q.coeff (n + 1) * (r : ℝ) ^ (n + 1)| =
          (|c n| / (Nat.succ n : ℝ)) * (r : ℝ) ^ n * (r : ℝ) := by
        change |(c n / (Nat.succ n : ℝ)) * (r : ℝ) ^ (n + 1)| = _
        rw [pow_succ, abs_mul, abs_div, abs_mul, abs_of_nonneg r.coe_nonneg,
          abs_of_nonneg (pow_nonneg r.coe_nonneg _), abs_of_nonneg (zero_le_one.trans hn),
          mul_assoc]
      _ ≤ |c n| * (r : ℝ) ^ n * (r : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hn)
            (pow_nonneg r.coe_nonneg _)) r.coe_nonneg
      _ = (r : ℝ) * |c n * (r : ℝ) ^ n| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg r.coe_nonneg _)]
        ring
  have hsum : Summable (fun n => q.coeff n * (a + (r : ℝ) - a) ^ n) := by
    simp only [add_sub_cancel_left]
    apply Summable.of_norm
    simp only [Real.norm_eq_abs]
    exact (summable_nat_add_iff (f := fun n => |q.coeff n * (r : ℝ) ^ n|) 1).mp htail
  exact hreal ▸ q.ofReal_abs_sub_le_radius_of_summable hsum

/-- The shifted derivative coefficients of a centered power series have
exactly the convergence radius of the original series. -/
theorem radiusOfConvergence_derivative {a : ℝ} (c : ℕ → ℝ) :
    (FormalPowerSeriesCenteredAt.mk (a := a)
        (fun n => (Nat.succ n : ℝ) * c (Nat.succ n))).radiusOfConvergence =
      (FormalPowerSeriesCenteredAt.mk (a := a) c).radiusOfConvergence := by
  let p : FormalPowerSeriesCenteredAt a := ⟨c⟩
  let q : FormalPowerSeriesCenteredAt a := ⟨fun n => (Nat.succ n : ℝ) * c (Nat.succ n)⟩
  change q.radiusOfConvergence = p.radiusOfConvergence
  apply le_antisymm
  · have hp := radiusOfConvergence_le_primitive (a := a) q.coeff
    let Q : FormalPowerSeriesCenteredAt a :=
      ⟨fun | 0 => 0 | n + 1 => q.coeff n / (Nat.succ n : ℝ)⟩
    refine hp.trans (ENNReal.le_of_forall_nnreal_lt fun r hr => ?_)
    have hreal : ENNReal.ofReal |(a + (r : ℝ)) - a| = (r : ENNReal) := by
      simp [abs_of_nonneg r.coe_nonneg]
    have hs := Q.converges_absolutely_inside_radius (x := a + (r : ℝ)) (hreal.symm ▸ hr)
    have hcoeff (n : ℕ) : Q.coeff (n + 1) = p.coeff (n + 1) := by
      change ((Nat.succ n : ℝ) * c (Nat.succ n)) / (Nat.succ n : ℝ) = c (Nat.succ n)
      rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    have ht : Summable (fun n => |p.coeff (n + 1) * (r : ℝ) ^ (n + 1)|) := by
      simpa only [add_sub_cancel_left, hcoeff] using
        (summable_nat_add_iff
          (f := fun n => |Q.coeff n * ((a + (r : ℝ)) - a) ^ n|) 1).mpr hs
    have hsum : Summable (fun n => p.coeff n * (a + (r : ℝ) - a) ^ n) := by
      simp only [add_sub_cancel_left]
      apply Summable.of_norm
      simp only [Real.norm_eq_abs]
      exact (summable_nat_add_iff (f := fun n => |p.coeff n * (r : ℝ) ^ n|) 1).mp ht
    exact hreal ▸ p.ofReal_abs_sub_le_radius_of_summable hsum
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have hreal : ENNReal.ofReal |(a + (r : ℝ)) - a| = (r : ENNReal) := by
      simp [abs_of_nonneg r.coe_nonneg]
    let P := FormalMultilinearSeries.ofScalars ℝ p.coeff
    have hpos : 0 < p.radiusOfConvergence := (bot_le : (0 : ENNReal) ≤ _).trans_lt hr
    have hx : a + (r : ℝ) ∈ Metric.eball a P.radius := by
      simpa [Metric.mem_eball, edist_dist, Real.dist_eq, P,
        FormalPowerSeriesCenteredAt.radiusOfConvergence, hreal] using hr
    have hs := (p.hasFPowerSeriesOnBall_deriv hpos).hasSum_sub hx
    have hsum : Summable (fun n => q.coeff n * ((a + (r : ℝ)) - a) ^ n) := by
      simpa only [scalar_derivSeries_apply] using hs.summable
    exact hreal ▸ q.ofReal_abs_sub_le_radius_of_summable hsum


/-- The real factorial power series has infinite convergence radius. -/
lemma radiusOfConvergence_factorial_powerSeries :
    (FormalPowerSeriesCenteredAt.mk (a := (0 : ℝ))
      (fun n => (1 : ℝ) / Nat.factorial n)).radiusOfConvergence = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let p : FormalPowerSeriesCenteredAt 0 := ⟨fun n => (1 : ℝ) / Nat.factorial n⟩
  have hs : Summable (fun n => p.coeff n * ((r : ℝ) - 0) ^ n) := by
    simpa [p, div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial (r : ℝ)
  change (r : ENNReal) ≤ p.radiusOfConvergence
  simpa [abs_of_nonneg r.coe_nonneg] using p.ofReal_abs_sub_le_radius_of_summable hs

end Real

end

end
