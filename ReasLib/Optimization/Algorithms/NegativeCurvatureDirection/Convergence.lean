module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.Algorithms.NegativeCurvatureDirection
public import ReasLib.Optimization.LineSearch.NegativeCurvature
public import ReasLib.Analysis.Calculus.CriticalPoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
public import ReasLib.Optimization.LineSearch.DescentDirection
import ReasLib.Optimization.LineSearch.ExactConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationarity for negative-curvature direction methods

A finite run with zero tolerance and a small-gradient stop ends at a
critical point. For an infinite zero-tolerance run, descent keeps the
iterates in the initial relative sublevel set. If that set is closed and
bounded, compactness gives a convergent subsequence.

For a twice continuously differentiable objective on an open domain, every
subsequential limit in the closed relative sublevel set is critical. The
argument uses an angle bound for the directions obtained from the modified
Cholesky systems.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

open Filter
open scoped Gradient InnerProduct Topology

variable {n : ℕ} {f : NegativeCurvaturePoint n → ℝ} {D : Set (NegativeCurvaturePoint n)}

/-- A small-gradient stop at zero tolerance forces the recorded terminal gradient to vanish. -/
private theorem NegativeCurvatureDirectionMethodRun.terminalGradientZero_of_zeroTolerance
    (A : NegativeCurvatureDirectionMethodRun n f)
    (hε : A.ε = 0)
    (hTerminal : A.terminalStopsBySmallGradient) :
    A.g A.terminalIndex = 0 := by
  -- The terminal stopping inequality is `‖g_k‖ ≤ ε = 0`, so the terminal gradient norm is zero.
  rcases hTerminal with ⟨hNorm, _⟩
  exact norm_eq_zero.mp <| le_antisymm (by simpa [hε] using hNorm) (norm_nonneg _)

/-- For an objective twice continuously differentiable on an open domain containing the run’s
iterates, a finite negative-curvature run with genuine nonterminal line-search steps and a
small-gradient stop at zero tolerance ends at a critical point. -/
theorem NegativeCurvatureDirectionMethodRun.lastIterate_isCriticalPoint
    (A : NegativeCurvatureDirectionMethodRun n f)
    (hε : A.ε = 0)
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hSourceRun : A.IsSmallGradientRun)
    (hIterates_mem : ∀ k : ℕ, k ≤ A.terminalIndex + 1 → A.x k ∈ D) :
    ReasLib.IsCriticalPoint ℝ f A.lastIterate := by
  rcases hSourceRun with ⟨_, hTerminal⟩
  -- The small-gradient branch stops at the terminal iterate.
  have hLast : A.lastIterate = A.x A.terminalIndex :=
    A.lastIterate_eq_terminalIndex hTerminal
  have hGradientZeroRecorded : A.g A.terminalIndex = 0 :=
    A.terminalGradientZero_of_zeroTolerance hε hTerminal
  have hGradientZero :
      gradient f (A.x A.terminalIndex) = 0 := by
    simpa [A.gradient_eq A.terminalIndex le_rfl] using hGradientZeroRecorded
  have hTerminalMem : A.x A.terminalIndex ∈ D :=
    hIterates_mem A.terminalIndex (Nat.le_succ A.terminalIndex)
  have hDifferentiable :
      DifferentiableAt ℝ f (A.x A.terminalIndex) := by
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD_open.mem_nhds hTerminalMem)).differentiableAt_one
  -- The terminal gradient vanishes and the objective is differentiable there.
  rw [hLast, ReasLib.isCriticalPoint_iff_gradient_eq_zero]
  exact ⟨hGradientZero, hDifferentiable⟩

variable {xBar x₀ : NegativeCurvaturePoint n} {x : ℕ → NegativeCurvaturePoint n}

namespace ZeroToleranceNegativeCurvatureRun

/-- Strict objective decrease keeps every iterate in the relative sublevel determined by
`xBar` when the starting point belongs to that sublevel. -/
theorem iterates_mem_levelSet
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (hx₀ : x₀ ∈ negativeCurvatureLevelSet D f xBar) :
    ∀ k : ℕ, x k ∈ negativeCurvatureLevelSet D f xBar := by
  intro k
  induction k with
  | zero =>
      -- The starting iterate is exactly `x₀`, so it inherits the initial level-set membership.
      simpa only [hAlgorithm.x_zero] using hx₀
  | succ k hk =>
      -- One-step strict decrease propagates the objective bound to the next iterate.
      exact mem_negativeCurvatureLevelSet_iff.2
        ⟨hAlgorithm.iterates_mem (k + 1),
          (hAlgorithm.strictDecrease k).le.trans (mem_negativeCurvatureLevelSet_iff.1 hk).2⟩

/-- At zero tolerance, the direction at an iterate with nonzero gradient solves the modified
Cholesky linear system with the negative gradient as right-hand side. -/
theorem linearSystem_of_gradient_ne_zero
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (k : ℕ)
    (hGradient_ne : gradient f (x k) ≠ 0) :
    (modifiedCholeskySystemMatrix (hAlgorithm.L k) (hAlgorithm.dDiag k)).mulVec
        (hAlgorithm.d k).ofLp =
      -(gradient f (x k)).ofLp := by
  -- The `‖g_k‖ ≤ 0` branch would force `g_k = 0`, so only the linear-system branch survives.
  rcases hAlgorithm.iterateDirection k with hlinear | hsmall
  · simpa [hAlgorithm.gradient_eq k] using hlinear.2
  · have hgrad_zero : gradient f (x k) = 0 := by
      apply norm_eq_zero.mp
      have hnorm_le : ‖gradient f (x k)‖ ≤ 0 := by
        simpa [hAlgorithm.gradient_eq k] using hsmall.1
      exact le_antisymm hnorm_le (norm_nonneg _)
    exact False.elim (hGradient_ne hgrad_zero)

/-- The objective values at the iterates immediately after a convergent subsequence converge
to the same objective value, by monotonicity and continuity at the limit. -/
private theorem tendsto_objective_shiftedSubseq
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hCont : ContinuousAt f xStar)
    (hTendsto : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    Tendsto (fun n ↦ f (x (φ n + 1))) atTop (nhds (f xStar)) := by
  have hObjectiveTendsto :
      Tendsto (fun n ↦ f (x (φ n))) atTop (nhds (f xStar)) :=
    hCont.tendsto.comp hTendsto
  have hObjectiveTendstoSucc :
      Tendsto (fun n ↦ f (x (φ (n + 1)))) atTop (nhds (f xStar)) :=
    hObjectiveTendsto.comp (tendsto_add_atTop_nat 1)
  have hAntitone : Antitone (fun k : ℕ ↦ f (x k)) := by
    -- The recorded strict objective decrease upgrades to antitonicity on `ℕ`.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (hAlgorithm.strictDecrease k).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    hObjectiveTendstoSucc hObjectiveTendsto ?_ ?_
  · intro n
    exact hAntitone (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self n)))
  · intro n
    exact (hAlgorithm.strictDecrease (φ n)).le

/-- If the run starts in a closed relative sublevel, any convergent subsequence of its
iterates has its limit in that sublevel. -/
theorem subseq_limit_mem_levelSet
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (hx₀ : x₀ ∈ negativeCurvatureLevelSet D f xBar)
    (hLevel_closed : IsClosed (negativeCurvatureLevelSet D f xBar))
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (hTendsto : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    xStar ∈ negativeCurvatureLevelSet D f xBar := by
  have hLevelEventually :
      ∀ᶠ n in atTop, (x ∘ φ) n ∈ negativeCurvatureLevelSet D f xBar :=
    Filter.Eventually.of_forall fun n ↦
      iterates_mem_levelSet hAlgorithm hx₀ (φ n)
  -- Closedness keeps the whole convergent subsequence inside the original level set.
  exact hLevel_closed.mem_of_tendsto hTendsto hLevelEventually

/-- The positive-definite corrected system gives a descent direction at every iterate
with nonzero gradient. -/
theorem isDescentDirectionAt
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (k : ℕ)
    (hGradient_ne : gradient f (x k) ≠ 0) :
    IsDescentDirectionAt f (x k) (hAlgorithm.d k) := by
  -- Rewrite the descent predicate to the gradient-pairing inequality.
  rw [isDescentDirectionAt_iff]
  have hd_ne : hAlgorithm.d k ≠ 0 := by
    intro hd_zero
    have hsystem :
        (0 : Fin n → ℝ) = -(gradient f (x k)).ofLp := by
      simpa [hd_zero] using
        linearSystem_of_gradient_ne_zero hAlgorithm k hGradient_ne
    have hzero : gradient f (x k) = 0 := by
      simpa using hsystem.symm
    exact hGradient_ne hzero
  have hpos :
      0 <
        dotProduct (hAlgorithm.d k).ofLp
          ((modifiedCholeskySystemMatrix (hAlgorithm.L k) (hAlgorithm.dDiag k)).mulVec
            (hAlgorithm.d k).ofLp) :=
    Matrix.PosDef.dotProduct_mulVec_pos (hAlgorithm.corrected_posDef k) (by simpa using hd_ne)
  have hrewrite :
      dotProduct (hAlgorithm.d k).ofLp
          ((modifiedCholeskySystemMatrix (hAlgorithm.L k) (hAlgorithm.dDiag k)).mulVec
            (hAlgorithm.d k).ofLp) =
        -inner ℝ (hAlgorithm.g k) (hAlgorithm.d k) := by
    rw [linearSystem_of_gradient_ne_zero hAlgorithm k hGradient_ne, dotProduct_neg]
    rw [← hAlgorithm.gradient_eq k]
    have hdot :
        dotProduct (hAlgorithm.d k).ofLp (hAlgorithm.g k).ofLp =
          inner ℝ (hAlgorithm.g k) (hAlgorithm.d k) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hdot]
  have hInnerNeg : inner ℝ (hAlgorithm.g k) (hAlgorithm.d k) < 0 := by
    linarith
  simpa [hAlgorithm.gradient_eq k] using hInnerNeg

end ZeroToleranceNegativeCurvatureRun

/-- Near a point of an open `C²` domain, a small closed ball lies in the domain and the gradient
is uniformly continuous there and agrees with the derivative throughout the ball. -/
private theorem NegativeCurvatureDirection.gradient_uniformContinuousOn_closedBall
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    {xStar : NegativeCurvaturePoint n}
    (hxStar_mem : xStar ∈ D) :
    ∃ r > 0,
      Metric.closedBall xStar r ⊆ D ∧
      UniformContinuousOn (gradient f) (Metric.closedBall xStar r) ∧
      ∀ y ∈ Metric.closedBall xStar r, HasGradientAt f (gradient f y) y := by
  rcases Metric.mem_nhds_iff.mp (hD_open.mem_nhds hxStar_mem) with ⟨r, hr_pos, hr_ball⟩
  have hclosed_subset : Metric.closedBall xStar (r / 2) ⊆ D := by
    intro y hy
    apply hr_ball
    have hy_lt : dist y xStar < r := by
      calc
        dist y xStar ≤ r / 2 := hy
        _ < r := by linarith
    simpa [Metric.mem_ball, dist_comm] using hy_lt
  have hgrad_cont : ContinuousOn (gradient f) (Metric.closedBall xStar (r / 2)) := by
    intro y hy
    exact ((hC2.contDiffAt (hD_open.mem_nhds (hclosed_subset hy))).continuousAt_gradient
      (by norm_num)).continuousWithinAt
  have hhasGradient :
      ∀ y ∈ Metric.closedBall xStar (r / 2), HasGradientAt f (gradient f y) y := by
    intro y hy
    have hy_mem : y ∈ D := hclosed_subset hy
    have hyDiff : DifferentiableAt ℝ f y :=
      (hC2.contDiffAt (hD_open.mem_nhds hy_mem)).differentiableAt (by norm_num)
    -- On the whole closed ball, the canonical gradient agrees with the derivative.
    exact hyDiff.hasGradientAt
  refine ⟨r / 2, by positivity, hclosed_subset, ?_, hhasGradient⟩
  exact (isCompact_closedBall xStar (r / 2)).uniformContinuousOn_of_continuous hgrad_cont

namespace ZeroToleranceNegativeCurvatureRun

/-- Uniform descent gives a fixed positive margin below `π / 2` for the angle between the
search direction and the negative gradient at every iterate with nonzero gradient. -/
private theorem uniformAngleGap
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x) :
    ∃ μ > 0, ∀ k : ℕ, gradient f (x k) ≠ 0 →
      InnerProductGeometry.angle (hAlgorithm.d k) (-(gradient f (x k))) ≤
        Real.pi / 2 - μ := by
  rcases hAlgorithm.descentEstimate with ⟨κ, hκ, hestimate⟩
  refine ⟨Real.pi / 2 - Real.arccos (1 / κ), ?_, ?_⟩
  · -- The reciprocal bound from the uniform descent certificate gives a positive angle gap.
    have harccos_lt :
        Real.arccos (1 / κ) < Real.pi / 2 :=
      (Real.arccos_lt_pi_div_two).2 (one_div_pos.mpr hκ)
    linarith
  · intro k hk
    let θ := InnerProductGeometry.angle (hAlgorithm.d k) (-(gradient f (x k)))
    have hestimate' :
        (1 / κ) * ‖gradient f (x k)‖ ≤
          -(inner ℝ (gradient f (x k)) (hAlgorithm.d k) / ‖hAlgorithm.d k‖) := by
      -- Rewrite the pairing in the form used by the cosine identity.
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hestimate k hk
    have hcos_times :
        (1 / κ) * ‖gradient f (x k)‖ ≤ ‖gradient f (x k)‖ * Real.cos θ := by
      rw [show θ = InnerProductGeometry.angle (hAlgorithm.d k) (-(gradient f (x k))) from rfl,
        LineSearch.norm_gradient_mul_cos_angle]
      exact hestimate'
    have hcos_lower : 1 / κ ≤ Real.cos θ := by
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hk)
      simpa only [mul_comm _ (Real.cos θ)] using hcos_times
    have hθ_nonneg : 0 ≤ θ := by
      simpa [θ] using
        InnerProductGeometry.angle_nonneg (hAlgorithm.d k) (-(gradient f (x k)))
    have hθ_le_pi : θ ≤ Real.pi := by
      simpa [θ] using
        InnerProductGeometry.angle_le_pi (hAlgorithm.d k) (-(gradient f (x k)))
    have hθ_le_arccos : θ ≤ Real.arccos (1 / κ) := by
      -- Monotonicity of `arccos` converts the cosine lower bound into an angle upper bound.
      have harccos_cmp :
          Real.arccos (Real.cos θ) ≤ Real.arccos (1 / κ) :=
        Real.arccos_le_arccos hcos_lower
      simpa [Real.arccos_cos hθ_nonneg hθ_le_pi] using harccos_cmp
    change θ ≤ Real.pi / 2 - (Real.pi / 2 - Real.arccos (1 / κ))
    linarith only [hθ_le_arccos]

/-- An infinite zero-tolerance negative-curvature run starting in a bounded closed relative
sublevel has a subsequence converging to a point of that sublevel. -/
theorem exists_subseq_limit_mem_levelSet
    (hLevel_bounded : Bornology.IsBounded (negativeCurvatureLevelSet D f xBar))
    (hLevel_closed : IsClosed (negativeCurvatureLevelSet D f xBar))
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (hx₀ : x₀ ∈ negativeCurvatureLevelSet D f xBar) :
    ∃ xStar : NegativeCurvaturePoint n,
      xStar ∈ negativeCurvatureLevelSet D f xBar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds xStar) := by
  -- Convert closedness and boundedness into compactness of the level set.
  have hCompact : IsCompact (negativeCurvatureLevelSet D f xBar) :=
    Metric.isCompact_of_isClosed_isBounded hLevel_closed hLevel_bounded
  have hmem :
      ∀ k : ℕ, x k ∈ negativeCurvatureLevelSet D f xBar :=
    iterates_mem_levelSet hAlgorithm hx₀
  -- Sequential compactness supplies a convergent subsequence whose limit stays in the level set.
  exact hCompact.tendsto_subseq hmem

/-- If the objective is twice continuously differentiable on an open domain and the run
starts in a closed relative sublevel, every subsequential limit of the infinite
zero-tolerance negative-curvature run is a critical point. -/
theorem subseq_limit_isCriticalPoint
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevel_closed : IsClosed (negativeCurvatureLevelSet D f xBar))
    (hAlgorithm : ZeroToleranceNegativeCurvatureRun f D x₀ x)
    (hx₀ : x₀ ∈ negativeCurvatureLevelSet D f xBar)
    {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hTendsto : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    ReasLib.IsCriticalPoint ℝ f xStar := by
  have hxStar_level :
      xStar ∈ negativeCurvatureLevelSet D f xBar :=
    subseq_limit_mem_levelSet hAlgorithm hx₀ hLevel_closed hTendsto
  have hxStar_mem : xStar ∈ D := (mem_negativeCurvatureLevelSet_iff.1 hxStar_level).1
  have hDifferentiable :
      DifferentiableAt ℝ f xStar := by
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD_open.mem_nhds hxStar_mem)).differentiableAt_one
  have hCont : ContinuousAt f xStar := by
    exact
      ((show ContDiffOn ℝ 0 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD_open.mem_nhds hxStar_mem)).continuousAt
  rw [ReasLib.isCriticalPoint_iff_gradient_eq_zero]
  refine ⟨?_, hDifferentiable⟩
  by_contra hGradient_ne
  -- A tail of the convergent subsequence lies in a small closed ball, where a normalized trial
  -- step gives a uniform objective drop.
  obtain ⟨μ, hμ_pos, hAngle⟩ := uniformAngleGap hAlgorithm
  obtain ⟨ε, hε_pos, Ngrad, hGradLower⟩ :=
    ReasLib.subseq_gradient_norm_eventually_ge
      hD_open hC2 hxStar_mem hTendsto hGradient_ne
  obtain ⟨r, hr_pos, _, hgrad_uc, hhasGradient⟩ :=
    NegativeCurvatureDirection.gradient_uniformContinuousOn_closedBall hD_open hC2 hxStar_mem
  have hhalf_pos : 0 < r / 2 := by
    positivity
  have hBallEventually :
      ∀ᶠ n in atTop, x (φ n) ∈ Metric.ball xStar (r / 2) := by
    exact hTendsto.eventually (Metric.ball_mem_nhds xStar hhalf_pos)
  rcases hBallEventually.exists_forall_of_atTop with ⟨Nball, hNball⟩
  let N : ℕ := max Ngrad Nball
  let xs : ℕ → NegativeCurvaturePoint n := fun k ↦ x (φ (k + N))
  let ds : ℕ → NegativeCurvaturePoint n := fun k ↦ hAlgorithm.d (φ (k + N))
  let ηBall : ℝ := (ε * Real.sin μ) / 2
  have hηBall_pos : 0 < ηBall := by
    have hsin_pos : 0 < Real.sin μ :=
      LineSearch.sin_pos_of_angle_le_pi_div_two_sub (ds 0) (-gradient f (xs 0)) hμ_pos
        (by
          have hbound := hGradLower N (Nat.le_max_left _ _)
          have hne := norm_pos_iff.mp (lt_of_lt_of_le hε_pos hbound)
          simpa [xs, ds] using hAngle (φ N) hne)
    positivity
  rcases (Metric.uniformContinuousOn_iff_le.mp hgrad_uc) ηBall hηBall_pos with
    ⟨αuc, hαuc_pos, hαuc_spec⟩
  let αbar : ℝ := min (r / 2) αuc
  have hαbar_pos : 0 < αbar := by
    dsimp [αbar]
    exact lt_min hhalf_pos hαuc_pos
  have hαbar_le_half : αbar ≤ r / 2 := by
    dsimp [αbar]
    exact min_le_left _ _
  have hαbar_le_αuc : αbar ≤ αuc := by
    dsimp [αbar]
    exact min_le_right _ _
  have hxsGrad_ne : ∀ k : ℕ, gradient f (xs k) ≠ 0 := by
    intro k
    have hkNgrad : Ngrad ≤ k + N := by
      exact le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
    have hbound := hGradLower (k + N) hkNgrad
    exact norm_pos_iff.mp (lt_of_lt_of_le hε_pos hbound)
  have hDescentTail :
      ∀ k : ℕ, gradient f (xs k) ≠ 0 → IsDescentDirectionAt f (xs k) (ds k) := by
    intro k hk
    simpa [xs, ds] using
      isDescentDirectionAt
        hAlgorithm (φ (k + N)) hk
  have hAngleTail :
      ∀ k : ℕ, gradient f (xs k) ≠ 0 →
        InnerProductGeometry.angle (ds k) (-(gradient f (xs k))) ≤ Real.pi / 2 - μ := by
    intro k hk
    simpa [xs, ds] using hAngle (φ (k + N)) hk
  have hαbar_spec :
      ∀ ⦃y z : NegativeCurvaturePoint n⦄,
        y ∈ Metric.closedBall xStar r →
        z ∈ Metric.closedBall xStar r →
        dist y z ≤ αbar →
        ‖gradient f y - gradient f z‖ ≤ ηBall := by
    intro y z hy hz hdist
    simpa only [dist_eq_norm] using hαuc_spec y hy z hz (hdist.trans hαbar_le_αuc)
  have hxsNear :
      ∀ k : ℕ, xs k ∈ Metric.closedBall xStar (r / 2) := by
    intro k
    have hkNball : Nball ≤ k + N := by
      exact le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)
    have hkBall : x (φ (k + N)) ∈ Metric.ball xStar (r / 2) :=
      hNball (k + N) hkNball
    exact Metric.mem_closedBall.2 (le_of_lt (by simpa [Metric.mem_ball, dist_comm] using hkBall))
  have htrialDrop :
      ∀ k : ℕ,
        f (xs k + αbar • ((‖ds k‖)⁻¹ • ds k)) ≤
          f (xs k) - αbar * (ε * Real.sin μ) / 2 := by
    intro k
    have hstep_mem :
        ∀ s ∈ Set.Icc (0 : ℝ) αbar,
          xs k + s • ((‖ds k‖)⁻¹ • ds k) ∈ Metric.closedBall xStar r := by
      intro s hs
      have hdesc : IsDescentDirectionAt f (xs k) (ds k) :=
        hDescentTail k (hxsGrad_ne k)
      have hds_ne : ds k ≠ 0 := hdesc.direction_ne
      have hu_norm : ‖((‖ds k‖)⁻¹ • ds k)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hds_ne))]
        field_simp [norm_ne_zero_iff.mpr hds_ne]
      have hbase_dist :
          dist (xs k) xStar ≤ r / 2 :=
        hxsNear k
      refine Metric.mem_closedBall.2 ?_
      calc
        dist (xs k + s • ((‖ds k‖)⁻¹ • ds k)) xStar ≤
            dist (xs k + s • ((‖ds k‖)⁻¹ • ds k)) (xs k) + dist (xs k) xStar := by
              exact dist_triangle _ _ _
        _ = ‖s • ((‖ds k‖)⁻¹ • ds k)‖ + dist (xs k) xStar := by
              rw [dist_eq_norm (xs k + _) (xs k), add_sub_cancel_left]
        _ = |s| * ‖((‖ds k‖)⁻¹ • ds k)‖ + dist (xs k) xStar := by
              rw [norm_smul, Real.norm_eq_abs]
        _ = s + dist (xs k) xStar := by
              rw [hu_norm, abs_of_nonneg hs.1]
              ring
        _ ≤ αbar + r / 2 := by
              exact add_le_add hs.2 hbase_dist
        _ ≤ r / 2 + r / 2 := by
              exact add_le_add hαbar_le_half le_rfl
        _ = r := by ring
    have hdrop :=
      LineSearch.normalized_ray_trial_drop
        f (Metric.closedBall xStar r) (xs k) (ds k) μ αbar ε
        (hDescentTail k (hxsGrad_ne k)).direction_ne hhasGradient hμ_pos
        (hAngleTail k (hxsGrad_ne k)) hαbar_pos hαbar_spec
        (by
          have hbound := hGradLower (k + N)
            (le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
          simpa [xs] using hbound)
        hstep_mem
    exact hdrop
  let η : ℝ := αbar * (ε * Real.sin μ) / 2
  have hη_pos : 0 < η := by
    have hprod_pos : 0 < αbar * ((ε * Real.sin μ) / 2) :=
      mul_pos hαbar_pos hηBall_pos
    simpa [η, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hprod_pos
  have hAcceptedDrop :
      ∀ k : ℕ, f (x (φ (k + N) + 1)) ≤ f (xs k) - η := by
    intro k
    have htrial_nonneg : 0 ≤ αbar / ‖ds k‖ := by
      exact div_nonneg hαbar_pos.le (norm_nonneg _)
    have hopt :
        LineSearch.profile f (xs k) (ds k) (hAlgorithm.α (φ (k + N))) ≤
          LineSearch.profile f (xs k) (ds k) (αbar / ‖ds k‖) :=
      (hAlgorithm.exactLineSearch (φ (k + N))).optimal htrial_nonneg
    have haccepted :
        f (x (φ (k + N) + 1)) ≤
          f (xs k + αbar • ((‖ds k‖)⁻¹ • ds k)) := by
      simpa [xs, ds, LineSearch.profile_apply, hAlgorithm.update (φ (k + N)),
        div_eq_mul_inv, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hopt
    have htrial :
        f (xs k + αbar • ((‖ds k‖)⁻¹ • ds k)) ≤ f (xs k) - η := by
      simpa [η] using htrialDrop k
    exact haccepted.trans htrial
  have hValueTendsto :
      Tendsto (fun n ↦ f (x (φ n))) atTop (nhds (f xStar)) :=
    hCont.tendsto.comp hTendsto
  have hValueTailTendsto :
      Tendsto (fun k ↦ f (xs k)) atTop (nhds (f xStar)) := by
    simpa [xs, Function.comp_def] using
      hValueTendsto.comp (tendsto_add_atTop_nat N)
  have hShiftedTendsto :
      Tendsto (fun n ↦ f (x (φ n + 1))) atTop (nhds (f xStar)) :=
    tendsto_objective_shiftedSubseq hAlgorithm hφ hCont hTendsto
  have hShiftedTailTendsto :
      Tendsto (fun k ↦ f (x (φ (k + N) + 1))) atTop (nhds (f xStar)) := by
    simpa [Function.comp_def] using hShiftedTendsto.comp (tendsto_add_atTop_nat N)
  have hRightTendsto :
      Tendsto (fun k ↦ f (xs k) - η) atTop (nhds (f xStar - η)) := by
    exact hValueTailTendsto.sub tendsto_const_nhds
  have hStrictEventually :
      ∀ᶠ k in atTop, f (xs k) - η < f (x (φ (k + N) + 1)) := by
    have hSep : f xStar - η < f xStar := by
      linarith
    exact hRightTendsto.eventually_lt hShiftedTailTendsto hSep
  obtain ⟨k, hk⟩ := hStrictEventually.exists
  exact (not_lt_of_ge (hAcceptedDrop k)) hk

end ZeroToleranceNegativeCurvatureRun
