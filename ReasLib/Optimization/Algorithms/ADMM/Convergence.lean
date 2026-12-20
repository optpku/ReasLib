/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Convergence
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCases
public import ReasLib.Optimization.Algorithms.ADMM.ImageReduction
public import ReasLib.Optimization.Algorithms.ADMM.ReducedConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitLimit
public import ReasLib.Optimization.Algorithms.ADMM.ReducedTransport
public import ReasLib.Optimization.Algorithms.ADMM.UniformConvergence

/-!
# Convergence of exact two-block ADMM

For closed proper convex objectives with a KKT point, a positive penalty and
relaxation in `(0, 377/200]`, exact ADMM converges in both constraint images.
The primal residual and second-image increments tend to zero, the objective
values tend to the optimum, and the multipliers converge to an optimal
multiplier.

The argument passes to a proximal iteration in the constraint images.
If both constraint maps are injective, the image limits also give convergence
of the full primal-dual trajectory to a KKT triple.

This module uses the exact rational certificates for the bound `377/200`.
For the uniform convergence predicates and abstract endpoint, import
`ReasLib.Optimization.Algorithms.ADMM.UniformConvergence`. For convergence
of the finite-dimensional convex algorithm, import
`ReasLib.Optimization.Algorithms.ADMM.ConvexConvergence`.
If a finite-memory certificate is already available, use
`ReasLib.Optimization.Algorithms.ADMM.ImageConvergence` for the general
convergence result with that certificate as a hypothesis.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

public section

namespace ADMM

/-- For a closed proper convex problem with a KKT point and a positive-parameter
exact trajectory, the image reduction has closed proper convex objectives,
a KKT point, and optimal value equal to the original value divided by the penalty. -/
private theorem reducedProblemData {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    IsClosedProperConvex (P.reduced β).f ∧
      IsClosedProperConvex (P.reduced β).g ∧
      (∃ q v u, (P.reduced β).IsKKT q v u) ∧
      (P.reduced β).optimalValue = P.optimalValue / (β : EReal) := by
  -- Collect convexity, KKT existence, and the optimal-value identity from the
  -- image-reduction API before any orbit argument is attempted.
  refine ⟨Problem.reducedFirst_isClosedProperConvex P hf hg hKKT hβ hγ z,
    Problem.reducedSecond_isClosedProperConvex P hf hg hKKT hβ hγ z,
    Problem.reduced_exists_kkt P hf hg hKKT hβ hγ z,
    Problem.reduced_optimalValue P hf hg hKKT hβ hγ z⟩

/-- Image reduction sends the exact trajectory of a closed proper convex problem
with a KKT point and positive parameters to two proximal updates and a scaled
multiplier recurrence. -/
private theorem reducedTrajectoryLaws {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ) :
    ∀ k,
      IsProxPoint (P.reduced β).f
        (-(P.B.mulVec (z.y k) - P.b) - β⁻¹ • z.multiplier k)
        (P.A.mulVec (z.x (k + 1))) ∧
      IsProxPoint (P.reduced β).g
        (-P.A.mulVec (z.x (k + 1)) - β⁻¹ • z.multiplier k)
        (P.B.mulVec (z.y (k + 1)) - P.b) ∧
      β⁻¹ • z.multiplier (k + 1) = β⁻¹ • z.multiplier k +
        γ • (P.A.mulVec (z.x (k + 1)) +
          (P.B.mulVec (z.y (k + 1)) - P.b)) := by
  -- The three conjuncts are exactly the two reduced proximal updates and the
  -- scaled multiplier update supplied by the trajectory bridge lemmas.
  intro k
  exact ⟨Trajectory.firstImage_isProxPoint P hf hg hKKT hβ hγ z k,
    Trajectory.secondImage_isProxPoint P hf hg hKKT hβ hγ z k,
    Trajectory.scaledMultiplier_imageUpdate P hf hg hKKT hβ hγ z k⟩

/-- The two primal coordinates of a KKT triple for the image-reduced problem sum to zero. -/
private theorem reducedKKT_feasible_zero {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    {β : ℝ} {q v u : Fin m → ℝ}
    (h : (P.reduced β).IsKKT q v u) : q + v = 0 := by
  -- The reduced matrices are identities and its right-hand side is zero.
  simpa only [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
    Matrix.one_mulVec, add_sub_cancel_right] using h.feasible

/-- The image-reduced exact orbit converges in its first image, shifted second
image, and scaled multiplier coordinates, with the corresponding original
optimality conclusions. -/
private theorem reducedOrbitConverges {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    ∃ qBar vBar uBar,
      Filter.Tendsto (fun k ↦ P.A.mulVec (z.x k)) Filter.atTop (nhds qBar) ∧
      Filter.Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) Filter.atTop (nhds vBar) ∧
      Filter.Tendsto
        (fun k ↦ P.A.mulVec (z.x k) + (P.B.mulVec (z.y k) - P.b))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ (P.B.mulVec (z.y k) - P.b) -
          (P.B.mulVec (z.y (k - 1)) - P.b)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ z.objectiveValue k / (β : EReal)) Filter.atTop
        (nhds (P.optimalValue / (β : EReal))) ∧
      P.IsOptimalMultiplier (β • uBar) ∧
      Filter.Tendsto (fun k ↦ β⁻¹ • z.multiplier k) Filter.atTop (nhds uBar) ∧
      ∀ hA : Function.Injective P.A.mulVec, Function.Injective P.B.mulVec →
      ∀ xBar yBar, P.A.mulVec xBar = qBar → P.B.mulVec yBar - P.b = vBar →
        P.IsKKT xBar yBar (β • uBar) := by
  -- Reduce the original problem without imposing ranks on either constraint map.
  have hdata := reducedProblemData P hf hg hKKT hβ hγ z
  have hlaws := reducedTrajectoryLaws P hf hg hKKT hβ hγ z
  have hsubgrad := reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z
  obtain ⟨qStar, vStar, uStar, hReducedKKT⟩ := hdata.2.2.1
  have hfeasible : qStar + vStar = 0 := reducedKKT_feasible_zero P hReducedKKT
  have hfStar : IsSubgradientAt (P.reduced β).f (-uStar) qStar := by
    simpa [Problem.reduced_A, Matrix.one_mulVec] using hReducedKKT.firstStationary
  have hgStar : IsSubgradientAt (P.reduced β).g (-uStar) vStar := by
    simpa [Problem.reduced_B, Matrix.one_mulVec] using hReducedKKT.secondStationary
  let qSeq : ℕ → Fin m → ℝ := fun k ↦ P.A.mulVec (z.x k)
  let vSeq : ℕ → Fin m → ℝ := fun k ↦ P.B.mulVec (z.y k) - P.b
  let uSeq : ℕ → Fin m → ℝ := fun k ↦ β⁻¹ • z.multiplier k
  have hrec : ∀ k, uSeq (k + 1) = uSeq k + γ • (qSeq (k + 1) + vSeq (k + 1)) :=
    fun k ↦ (hlaws k).2.2
  have hfirst : ∀ k, IsSubgradientAt (P.reduced β).f
      (-vSeq k - uSeq k - qSeq (k + 1)) (qSeq (k + 1)) :=
    fun k ↦ (hsubgrad k).1
  have hsecond : ∀ k, IsSubgradientAt (P.reduced β).g
      (-qSeq (k + 1) - uSeq k - vSeq (k + 1)) (vSeq (k + 1)) :=
    fun k ↦ (hsubgrad k).2
  -- The classical energy covers the open lower interval. Exact rational
  -- certificates cover the four adjoining closed upper intervals.
  have hparameter : γ < 3 / 2 ∨ ∃ ℓ, Nonempty (ADMM.FiniteMemory.Certificate ℓ γ) := by
    by_cases hsmall : γ < 3 / 2
    · exact Or.inl hsmall
    · exact Or.inr (ADMM.FiniteMemory.Reconstruction.exists_certificate (le_of_not_gt hsmall) hγ_bound)
  -- Both branches provide boundedness and square-summable residuals. A common
  -- compactness and summably perturbed energy argument gives whole-orbit limits.
  obtain ⟨qBar, vBar, uBar, hq, hv, hu⟩ := ConvergenceProof.reduced_orbit_converges
    hγ hdata.1 hdata.2.1 qSeq vSeq uSeq qStar vStar uStar hfeasible hfStar hgStar
    hrec hfirst hsecond hparameter
  obtain ⟨hlimitFeasible, hfbar, hgbar⟩ := ConvergenceProof.reduced_limit_stationary
    hdata.1 hdata.2.1 hγ.ne' hrec hfirst hsecond hq hv hu
  have hkkt : (P.reduced β).IsKKT qBar vBar uBar := by
    refine Problem.IsKKT.ofConditions ?_ ?_ ?_
    · simpa [Problem.reduced_A, Matrix.one_mulVec] using hfbar
    · simpa [Problem.reduced_B, Matrix.one_mulVec] using hgbar
    · simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
        Matrix.one_mulVec] using hlimitFeasible
  obtain ⟨hF, hG⟩ := ConvergenceProof.reduced_objectives_tendsto
    hdata.1 hdata.2.1 hfirst hsecond hq hv hu
  -- Support-plane transport identifies the original optimal multiplier even
  -- without primal representatives on the limiting image fibers.
  obtain ⟨hr, hd, hobjective, hopt, hcompatible⟩ :=
    ConvergenceProof.reducedOrbitConclusions_from_limits P hf hg hKKT hβ hγ z
      hq hv hu hkkt hF hG
  exact ⟨qBar, vBar, uBar, hq, hv, hr, hd, hobjective, hopt, hu, hcompatible⟩

/-- Convergence of the rank-free image variables, residuals, objective values,
and multipliers, together with the KKT identification of any compatible primal
limits. -/
private theorem rankFreeConvergenceBundle {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    ∃ qBar vBar multiplierBar,
      Filter.Tendsto (fun k ↦ P.A.mulVec (z.x k)) Filter.atTop (nhds qBar) ∧
      Filter.Tendsto (fun k ↦ P.B.mulVec (z.y k)) Filter.atTop (nhds vBar) ∧
      Filter.Tendsto z.primalResidual Filter.atTop (nhds 0) ∧
      Filter.Tendsto z.secondIncrement Filter.atTop (nhds 0) ∧
      Filter.Tendsto z.objectiveValue Filter.atTop (nhds P.optimalValue) ∧
      P.IsOptimalMultiplier multiplierBar ∧
      Filter.Tendsto z.multiplier Filter.atTop (nhds multiplierBar) ∧
      ∀ hA : Function.Injective P.A.mulVec, Function.Injective P.B.mulVec →
      ∀ xBar yBar, P.A.mulVec xBar = qBar → P.B.mulVec yBar = vBar →
        P.IsKKT xBar yBar multiplierBar := by
  -- Obtain the three reduced-coordinate limits and the resulting limits for the original problem.
  obtain ⟨qBar, vBar, uBar, hq, hv, hr, hd, hobj, hopt, hu, hkkt⟩ :=
    reducedOrbitConverges P hf hg hKKT hβ hγ hγ_bound z
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hβ_ereal_ne_bot : (β : EReal) ≠ ⊥ := EReal.coe_ne_bot β
  have hβ_ereal_ne_top : (β : EReal) ≠ ⊤ := EReal.coe_ne_top β
  have hβ_ereal_ne_zero : (β : EReal) ≠ 0 := EReal.coe_ne_zero.mpr hβ_ne
  -- Undo the affine shift in the second image coordinate.
  have hb : Filter.Tendsto (fun _ : ℕ ↦ P.b) Filter.atTop (nhds P.b) :=
    tendsto_const_nhds
  have hright : Filter.Tendsto (fun k ↦ P.B.mulVec (z.y k)) Filter.atTop
      (nhds (vBar + P.b)) := by
    simpa only [sub_add_cancel] using hv.add hb
  -- The reduced feasibility residual is the original primal residual.
  have hresidual : Filter.Tendsto z.primalResidual Filter.atTop (nhds 0) := by
    apply hr.congr'
    exact Filter.Eventually.of_forall fun k ↦ by
      rw [z.primalResidual_apply, add_sub_assoc]
  -- Cancellation of the affine shift identifies reduced and original increments.
  have hincrement : Filter.Tendsto z.secondIncrement Filter.atTop (nhds 0) := by
    apply hd.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    rw [z.secondIncrement_apply k hk, Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  -- Multiplication by the finite nonzero penalty recovers the original objective values.
  have hobjective : Filter.Tendsto z.objectiveValue Filter.atTop
      (nhds P.optimalValue) := by
    have hscaled := EReal.Tendsto.const_mul hobj
      (Or.inl hβ_ereal_ne_bot) (Or.inl hβ_ereal_ne_top)
    simpa only [EReal.mul_div_cancel hβ_ereal_ne_bot hβ_ereal_ne_top
      hβ_ereal_ne_zero] using hscaled
  -- Undo the positive penalty scaling in the multiplier coordinate.
  have hmultiplier : Filter.Tendsto z.multiplier Filter.atTop (nhds (β • uBar)) := by
    simpa only [smul_smul, mul_inv_cancel₀ hβ_ne, one_smul] using hu.const_smul β
  refine ⟨qBar, vBar + P.b, β • uBar, hq, hright, hresidual, hincrement,
    hobjective, hopt, hmultiplier, ?_⟩
  intro hA hB xBar yBar hxImage hyImage
  apply hkkt hA hB xBar yBar hxImage
  rw [hyImage]
  exact add_sub_cancel_right vBar P.b

/-- The first constraint images of an exact ADMM trajectory converge. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem leftImage_tendsto {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    ∃ q : Fin m → ℝ,
      Filter.Tendsto (fun k ↦ P.A.mulVec (z.x k)) Filter.atTop (nhds q) := by
  -- Project the first image limit from the common rank-free convergence bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact ⟨qBar, hq⟩

/-- The second constraint images of an exact ADMM trajectory converge. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem rightImage_tendsto {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    ∃ q : Fin m → ℝ,
      Filter.Tendsto (fun k ↦ P.B.mulVec (z.y k)) Filter.atTop (nhds q) := by
  -- Project the second image limit from the common rank-free convergence bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact ⟨vBar, hv⟩

/-- The primal residuals of an exact ADMM trajectory tend to zero. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem primalResidual_tendsto_zero {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    Filter.Tendsto z.primalResidual Filter.atTop (nhds 0) := by
  -- Project residual convergence from the common rank-free convergence bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact hr

/-- The second-block image increments of an exact ADMM trajectory tend to zero. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem secondIncrement_tendsto_zero {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    Filter.Tendsto z.secondIncrement Filter.atTop (nhds 0) := by
  -- Project second-image asymptotic regularity from the common convergence bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact hd

/-- Objective values along an exact ADMM trajectory tend to the constrained optimum. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem objective_tendsto {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    Filter.Tendsto z.objectiveValue Filter.atTop (nhds P.optimalValue) := by
  -- Project objective-value convergence from the common rank-free convergence bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact hobj

/-- Multipliers along an exact ADMM trajectory converge to an optimal multiplier. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem multiplier_tendsto_optimal {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) :
    ∃ multiplier, P.IsOptimalMultiplier multiplier ∧
      Filter.Tendsto z.multiplier Filter.atTop (nhds multiplier) := by
  -- Project the optimal multiplier and its convergence from the common bundle.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  exact ⟨multiplierBar, hopt, hmult⟩

/-- Injective constraint maps force an exact ADMM trajectory to converge to a KKT triple. This holds for closed proper convex objectives with
a KKT point, positive penalty, and relaxation in `(0, 377/200]`. -/
theorem trajectory_tendsto_kkt_of_injective {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hγ_bound : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) (hA : Function.Injective P.A.mulVec)
    (hB : Function.Injective P.B.mulVec) :
    ∃ xBar yBar multiplierBar, P.IsKKT xBar yBar multiplierBar ∧
      Filter.Tendsto (fun k ↦ (z.x k, z.y k, z.multiplier k)) Filter.atTop
        (nhds (xBar, yBar, multiplierBar)) := by
  -- First obtain the rank-free limits and their compatibility with primal preimages.
  obtain ⟨qBar, vBar, multiplierBar, hq, hv, hr, hd, hobj, hopt, hmult, hkkt⟩ :=
    rankFreeConvergenceBundle P hf hg hKKT hβ hγ hγ_bound z
  -- Injectivity makes the two image convergences reflect to primal convergence.
  obtain ⟨xBar, hxImage, hx⟩ :=
    Matrix.exists_tendsto_of_mulVec_tendsto P.A z.x qBar hA hq
  obtain ⟨yBar, hyImage, hy⟩ :=
    Matrix.exists_tendsto_of_mulVec_tendsto P.B z.y vBar hB hv
  refine ⟨xBar, yBar, multiplierBar, hkkt hA hB xBar yBar hxImage hyImage, ?_⟩
  -- Assemble the three component limits in the nested product topology.
  exact hx.prodMk_nhds (hy.prodMk_nhds hmult)

/-- Exact two-block ADMM converges uniformly for relaxation parameters in `(0, 377/200]`.
For closed proper convex objectives, a KKT point, and positive penalty, the residuals and
second-block image increments vanish, objective values and multipliers converge to optimal
limits, and the full trajectory converges to a KKT triple when both constraint maps are
injective. -/
theorem uniformConvergenceAt_of_le_377_div_200 {t : ℝ} (ht : 0 < t)
    (hUpper : t ≤ (377 : ℝ) / 200) : UniformConvergenceAt t := by
  intro n₁ n₂ m P hf hg hKKT β hβ z
  constructor
  · apply Trajectory.converges_iff.mpr
    refine ⟨primalResidual_tendsto_zero P hf hg hKKT hβ ht hUpper z,
      secondIncrement_tendsto_zero P hf hg hKKT hβ ht hUpper z, ?_,
      multiplier_tendsto_optimal P hf hg hKKT hβ ht hUpper z⟩
    simpa only [← Trajectory.objectiveValue_apply] using
      objective_tendsto P hf hg hKKT hβ ht hUpper z
  · intro hA hB
    exact Trajectory.convergesToKKT_iff.mpr
      (trajectory_tendsto_kkt_of_injective P hf hg hKKT hβ ht hUpper z hA hB)

/-- For closed proper convex objectives, an existing KKT triple, positive penalty, and
relaxation in `(0, 377/200]`, an exact trajectory has both constraint-image limits and
rank-free convergence, with convergence to a KKT triple when both maps are injective. -/
theorem Trajectory.hasConvergenceLimits_of_le_classical {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hOld : γ ≤ (377 : ℝ) / 200)
    (z : Trajectory P β γ) : z.HasConvergenceLimits := by
  refine ⟨leftImage_tendsto P hf hg hKKT hβ hγ hOld z,
    rightImage_tendsto P hf hg hKKT hβ hγ hOld z, ?_, ?_⟩
  · apply Trajectory.converges_iff.mpr
    refine ⟨primalResidual_tendsto_zero P hf hg hKKT hβ hγ hOld z,
      secondIncrement_tendsto_zero P hf hg hKKT hβ hγ hOld z, ?_,
      multiplier_tendsto_optimal P hf hg hKKT hβ hγ hOld z⟩
    simpa only [← Trajectory.objectiveValue_apply] using
      objective_tendsto P hf hg hKKT hβ hγ hOld z
  · intro hA hB
    exact Trajectory.convergesToKKT_iff.mpr
      (trajectory_tendsto_kkt_of_injective P hf hg hKKT hβ hγ hOld z hA hB)

end ADMM
