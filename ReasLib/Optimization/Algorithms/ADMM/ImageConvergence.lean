/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ImageReduction
public import ReasLib.Optimization.Algorithms.ADMM.ReducedConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitLimit
public import ReasLib.Optimization.Algorithms.ADMM.UniformConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Module
import ReasLib.Analysis.Matrix.Convergence
import ReasLib.Optimization.Algorithms.ADMM.ReducedTransport

/-!
# ADMM convergence in the constraint images

For closed proper convex objectives, an original KKT point, and positive
penalty, a finite-memory certificate gives convergence of both constraint
images and the scaled multiplier to a reduced KKT triple. Transporting the
reduced limits gives vanishing residuals and second-image increments,
convergence of objective values and multipliers, and full convergence to an
original KKT triple when both constraint maps are injective.

The primal residual and second-image increments are square summable. The
reduced objective gaps above the limiting support planes tend to zero.
Compatible endpoint certificates yield the image convergence and summability
results at each fixed relaxation in the closed interval.
-/

public section

set_option maxHeartbeats 500000

open Filter

namespace ADMM

open FiniteMemory ConvergenceProof

/-- For closed proper convex objectives with an original KKT point and a positive
penalty, a single finite-memory certificate ensures that the two constraint images
and the scaled multiplier of an exact trajectory converge to a reduced KKT triple,
with no additional numerical restriction on the relaxation parameter. -/
theorem exists_reduced_kkt_tendsto_of_certificate {ℓ n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (c : Certificate ℓ γ) (z : Trajectory P β γ) :
    ∃ qBar vBar uBar, (P.reduced β).IsKKT qBar vBar uBar ∧
      Tendsto (fun k ↦ P.A.mulVec (z.x k)) atTop (nhds qBar) ∧
      Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) atTop (nhds vBar) ∧
      Tendsto (fun k ↦ β⁻¹ • z.multiplier k) atTop (nhds uBar) := by
  have hγ := c.gamma_pos
  have hF := P.reducedFirst_isClosedProperConvex hf hg hKKT hβ hγ z
  have hG := P.reducedSecond_isClosedProperConvex hf hg hKKT hβ hγ z
  obtain ⟨qStar, vStar, uStar, hstar⟩ := P.reduced_exists_kkt hf hg hKKT hβ hγ z
  have hfeas : qStar + vStar = 0 := by
    simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
      Matrix.one_mulVec] using hstar.feasible
  have hfStar : IsSubgradientAt (P.reduced β).f (-uStar) qStar := by
    simpa [Problem.reduced_A, Matrix.one_mulVec] using hstar.firstStationary
  have hgStar : IsSubgradientAt (P.reduced β).g (-uStar) vStar := by
    simpa [Problem.reduced_B, Matrix.one_mulVec] using hstar.secondStationary
  have hgraph := ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z
  have hrec := Trajectory.scaledMultiplier_imageUpdate P hf hg hKKT hβ hγ z
  obtain ⟨qBar, vBar, uBar, hq, hv, hu⟩ := reduced_orbit_converges hγ hF hG
    (fun k ↦ P.A.mulVec (z.x k)) (fun k ↦ P.B.mulVec (z.y k) - P.b)
    (fun k ↦ β⁻¹ • z.multiplier k) qStar vStar uStar hfeas hfStar hgStar
    hrec (fun k ↦ (hgraph k).1) (fun k ↦ (hgraph k).2) (Or.inr ⟨ℓ, ⟨c⟩⟩)
  obtain ⟨hfeasible, hfbar, hgbar⟩ := reduced_limit_stationary hF hG
    (q := fun k ↦ P.A.mulVec (z.x k))
    (v := fun k ↦ P.B.mulVec (z.y k) - P.b)
    (u := fun k ↦ β⁻¹ • z.multiplier k)
    (qBar := qBar) (vBar := vBar) (uBar := uBar) (γ := γ) hγ.ne' hrec
    (fun k ↦ (hgraph k).1) (fun k ↦ (hgraph k).2) hq hv hu
  refine ⟨qBar, vBar, uBar, ?_, hq, hv, hu⟩
  refine Problem.IsKKT.ofConditions ?_ ?_ ?_
  · simpa [Problem.reduced_A, Matrix.one_mulVec] using hfbar
  · simpa [Problem.reduced_B, Matrix.one_mulVec] using hgbar
  · simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
      Matrix.one_mulVec] using hfeasible

/-- For closed proper convex objectives admitting an original KKT point, with positive
penalty and relaxation, convergence of the two reduced constraint images and the scaled
multiplier to a reduced KKT triple gives all original trajectory limits. If both constraint
maps are injective, the full trajectory converges to an original KKT triple. -/
theorem Trajectory.hasConvergenceLimits_of_reduced_limits {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ)
    {qBar vBar uBar : Fin m → ℝ}
    (hred : (P.reduced β).IsKKT qBar vBar uBar)
    (hq : Tendsto (fun k ↦ P.A.mulVec (z.x k)) atTop (nhds qBar))
    (hv : Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) atTop (nhds vBar))
    (hu : Tendsto (fun k ↦ β⁻¹ • z.multiplier k) atTop (nhds uBar)) :
    z.HasConvergenceLimits := by
  have hgraph := ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z
  obtain ⟨hF, hG⟩ := reduced_objectives_tendsto
    (q := fun k ↦ P.A.mulVec (z.x k))
    (v := fun k ↦ P.B.mulVec (z.y k) - P.b)
    (u := fun k ↦ β⁻¹ • z.multiplier k)
    (qBar := qBar) (vBar := vBar) (uBar := uBar)
    (P.reducedFirst_isClosedProperConvex hf hg hKKT hβ hγ z)
    (P.reducedSecond_isClosedProperConvex hf hg hKKT hβ hγ z)
    (fun k ↦ (hgraph k).1) (fun k ↦ (hgraph k).2) hq hv hu
  obtain ⟨hr, hd, hobj, hopt, hcompatible⟩ :=
    reducedOrbitConclusions_from_limits P hf hg hKKT hβ hγ z hq hv hu hred hF hG
  have hres : Tendsto z.primalResidual atTop (nhds 0) := by
    apply hr.congr'
    exact Filter.Eventually.of_forall fun k ↦ by
      rw [z.primalResidual_apply, add_sub_assoc]
  have hinc : Tendsto z.secondIncrement atTop (nhds 0) := by
    apply hd.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    rw [z.secondIncrement_apply k hk, Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  have hobjective : Tendsto (fun k ↦ P.objective (z.x k) (z.y k)) atTop
      (nhds P.optimalValue) := by
    have hscaled := EReal.Tendsto.const_mul hobj
      (Or.inl (EReal.coe_ne_bot β)) (Or.inl (EReal.coe_ne_top β))
    simpa only [EReal.mul_div_cancel (EReal.coe_ne_bot β) (EReal.coe_ne_top β)
      (EReal.coe_ne_zero.mpr hβ.ne')] using hscaled
  have hmult : Tendsto z.multiplier atTop (nhds (β • uBar)) := by
    simpa only [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul] using hu.const_smul β
  have hright : Tendsto (fun k ↦ P.B.mulVec (z.y k)) atTop (nhds (vBar + P.b)) := by
    have hb : Tendsto (fun _ : ℕ ↦ P.b) atTop (nhds P.b) := tendsto_const_nhds
    simpa only [sub_add_cancel] using hv.add hb
  refine ⟨⟨qBar, hq⟩, ⟨vBar + P.b, hright⟩,
    ⟨hres, hinc, hobjective, β • uBar, hopt, hmult⟩, ?_⟩
  intro hA hB
  obtain ⟨xBar, hx, hxs⟩ := Matrix.exists_tendsto_of_mulVec_tendsto P.A z.x qBar hA hq
  obtain ⟨yBar, hy, hys⟩ := Matrix.exists_tendsto_of_mulVec_tendsto P.B z.y
    (vBar + P.b) hB hright
  refine ⟨xBar, yBar, β • uBar, hcompatible hA hB xBar yBar hx ?_,
    hxs.prodMk_nhds (hys.prodMk_nhds hmult)⟩
  rw [hy, add_sub_cancel_right]

/-- A finite-memory certificate implies the full uniform convergence property
at its relaxation parameter: the residual and second-image increment vanish,
objective values converge to the optimum, and multipliers converge to an optimal
multiplier. If both constraint maps are injective, the full trajectory converges
to a KKT triple. -/
theorem uniformConvergenceAt_of_certificate {ℓ : ℕ} {γ : ℝ}
    (c : Certificate ℓ γ) : UniformConvergenceAt γ := by
  intro n₁ n₂ m P hf hg hKKT β hβ z
  obtain ⟨qBar, vBar, uBar, hred, hq, hv, hu⟩ :=
    ADMM.exists_reduced_kkt_tendsto_of_certificate P hf hg hKKT hβ c z
  exact (Trajectory.hasConvergenceLimits_of_reduced_limits P hf hg hKKT hβ
    c.gamma_pos z hred hq hv hu).2.2

/-- For closed proper convex objectives with an original KKT point and a positive
penalty, a finite-memory certificate gives square summability of the original primal
residual and second-image increment of every exact trajectory, including the finite
initial prefix. -/
theorem residual_increment_sq_summable_of_certificate {ℓ n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (c : Certificate ℓ γ) (z : Trajectory P β γ) :
    Summable (fun k ↦ ‖z.primalResidual k‖ ^ 2) ∧
      Summable (fun k ↦ ‖z.secondIncrement k‖ ^ 2) := by
  have hγ := c.gamma_pos
  have hF := P.reducedFirst_isClosedProperConvex hf hg hKKT hβ hγ z
  have hG := P.reducedSecond_isClosedProperConvex hf hg hKKT hβ hγ z
  obtain ⟨qStar, vStar, uStar, hstar⟩ := P.reduced_exists_kkt hf hg hKKT hβ hγ z
  have hfeas : qStar + vStar = 0 := by
    simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
      Matrix.one_mulVec] using hstar.feasible
  have hfStar : IsSubgradientAt (P.reduced β).f (-uStar) qStar := by
    simpa [Problem.reduced_A, Matrix.one_mulVec] using hstar.firstStationary
  have hgStar : IsSubgradientAt (P.reduced β).g (-uStar) vStar := by
    simpa [Problem.reduced_B, Matrix.one_mulVec] using hstar.secondStationary
  let q := fun k ↦ P.A.mulVec (z.x k)
  let v := fun k ↦ P.B.mulVec (z.y k) - P.b
  let u := fun k ↦ β⁻¹ • z.multiplier k
  let eta := fun k ↦ -(v k - vStar)
  let w := fun k ↦ γ⁻¹ • (u k - uStar)
  let phi := reducedNormalizedObjectives (P.reduced β).f (P.reduced β).g qStar vStar uStar
  have hgraph := ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z
  have hrec := Trajectory.scaledMultiplier_imageUpdate P hf hg hKKT hβ hγ z
  have hn := reduced_normalized_graph hγ.ne' hF hG q v u qStar vStar uStar hfeas
    hrec (fun k ↦ (hgraph k).1) (fun k ↦ (hgraph k).2)
  have hz := (reduced_normalized_data hF hG hfStar hgStar).2
  have hr := finiteMemory_residual_summable c phi eta w hz hn
  have hi := reduced_increment_summable hγ eta w (generated_pairing_nonneg phi eta w hz hn) hr
  have hrnorm : Summable (fun k ↦ ‖w (k + 1) - w k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_sq_le_coordinateSquare _) hr
  have hinorm : Summable (fun k ↦ ‖eta (k + 1) - eta k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_sq_le_coordinateSquare _) hi
  constructor
  · apply (summable_nat_add_iff 1).1
    apply hrnorm.congr
    intro k
    rw [show w (k + 1) - w k = q (k + 1) + v (k + 1) from
      scaled_multiplier_difference hγ.ne' q v u uStar hrec k]
    simp only [q, v, Trajectory.primalResidual_apply, add_sub_assoc]
  · apply (summable_nat_add_iff 1).1
    apply hinorm.congr
    intro k
    have heq : eta (k + 1) - eta k = -(z.secondIncrement (k + 1)) := by
      simp only [eta, v, Trajectory.secondIncrement, Nat.add_sub_cancel,
        Matrix.mulVec_sub]
      module
    rw [heq, norm_neg]

/-- When the two constraint images and scaled multiplier of an exact trajectory
converge to a reduced KKT triple under closed proper convexity, original KKT existence,
and positive penalty and relaxation, both reduced objective gaps above the limiting
support planes tend to zero, including at effective-domain boundaries. -/
theorem reduced_tilted_values_tendsto_zero {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (z : Trajectory P β γ)
    {qBar vBar uBar : Fin m → ℝ} (hred : (P.reduced β).IsKKT qBar vBar uBar)
    (hq : Tendsto (fun k ↦ P.A.mulVec (z.x k)) atTop (nhds qBar))
    (hv : Tendsto (fun k ↦ P.B.mulVec (z.y k) - P.b) atTop (nhds vBar))
    (hu : Tendsto (fun k ↦ β⁻¹ • z.multiplier k) atTop (nhds uBar)) :
    Tendsto (fun k ↦ (P.reduced β).f (P.A.mulVec (z.x k)) -
      (P.reduced β).f qBar +
      ((dotProduct uBar (P.A.mulVec (z.x k) - qBar) : ℝ) : EReal)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ (P.reduced β).g (P.B.mulVec (z.y k) - P.b) -
      (P.reduced β).g vBar +
      ((dotProduct uBar ((P.B.mulVec (z.y k) - P.b) - vBar) : ℝ) : EReal)) atTop (nhds 0) := by
  have hgraph := ADMM.reducedTrajectorySubgradientLaws P hf hg hKKT hβ hγ z
  have hfeas : qBar + vBar = 0 := by
    simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
      Matrix.one_mulVec] using hred.feasible
  have hfbar : IsSubgradientAt (P.reduced β).f (-uBar) qBar := by
    simpa [Problem.reduced_A, Matrix.one_mulVec] using hred.firstStationary
  have hgbar : IsSubgradientAt (P.reduced β).g (-uBar) vBar := by
    simpa [Problem.reduced_B, Matrix.one_mulVec] using hred.secondStationary
  exact reduced_orbit_tilted_values_tendsto_zero
    (q := fun k ↦ P.A.mulVec (z.x k))
    (v := fun k ↦ P.B.mulVec (z.y k) - P.b)
    (u := fun k ↦ β⁻¹ • z.multiplier k)
    (fun k ↦ (hgraph k).1) (fun k ↦ (hgraph k).2) hfeas hfbar hgbar hq hv hu

/-- For a problem with closed proper convex objectives, an original KKT point,
and positive penalty, compatible finite-memory certificates at two ordered relaxation
endpoints ensure that at every relaxation in the closed interval, the two constraint
images and scaled multiplier of each exact trajectory converge jointly to a reduced
KKT triple. -/
theorem exists_reduced_kkt_tendsto_of_endpoint_certificates {ℓ n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    {β γMinus γPlus γ : ℝ} (cMinus : Certificate ℓ γMinus)
    (cPlus : Certificate ℓ γPlus) (hEndpoints : γMinus < γPlus)
    (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) (hβ : 0 < β)
    (z : Trajectory P β γ) :
    ∃ qBar vBar uBar, (P.reduced β).IsKKT qBar vBar uBar ∧
      Filter.Tendsto
        (fun k ↦ (P.A.mulVec (z.x k), P.B.mulVec (z.y k) - P.b,
          β⁻¹ • z.multiplier k)) Filter.atTop (nhds (qBar, vBar, uBar)) := by
  let c := Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
    hLagMinus hLagPlus hOmega hEpsilon hZeta hMu
  obtain ⟨qBar, vBar, uBar, hkkt, hq, hv, hu⟩ :=
    ADMM.exists_reduced_kkt_tendsto_of_certificate P hf hg hKKT hβ c z
  exact ⟨qBar, vBar, uBar, hkkt, hq.prodMk_nhds (hv.prodMk_nhds hu)⟩

/-- For closed proper convex objectives with an original KKT point and positive
penalty, compatible finite-memory certificates at two ordered relaxation endpoints
ensure square summability of the primal residual of every exact trajectory at any
relaxation in the closed interval. -/
theorem residual_sq_summable_of_endpoint_certificates {ℓ n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    {β γMinus γPlus γ : ℝ} (cMinus : Certificate ℓ γMinus)
    (cPlus : Certificate ℓ γPlus) (hEndpoints : γMinus < γPlus)
    (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) (hβ : 0 < β)
    (z : Trajectory P β γ) :
    Summable (fun k ↦ ‖z.primalResidual k‖ ^ 2) := by
  let c := Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
    hLagMinus hLagPlus hOmega hEpsilon hZeta hMu
  exact (ADMM.residual_increment_sq_summable_of_certificate
    P hf hg hKKT hβ c z).1

/-- For closed proper convex objectives with an original KKT point and positive
penalty, compatible finite-memory certificates at two ordered relaxation endpoints
ensure square summability of the second-image increments of every exact trajectory
at any relaxation in the closed interval. -/
theorem second_increment_sq_summable_of_endpoint_certificates {ℓ n₁ n₂ m : ℕ}
    (P : Problem n₁ n₂ m) {β γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ)
    (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) (hβ : 0 < β)
    (z : Trajectory P β γ) :
    Summable (fun k ↦ ‖z.secondIncrement k‖ ^ 2) := by
  let c := Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
    hLagMinus hLagPlus hOmega hEpsilon hZeta hMu
  exact (ADMM.residual_increment_sq_summable_of_certificate
    P hf hg hKKT hβ c z).2

/-- Assume closed proper convex objectives, an original KKT point, and positive
penalty. At a relaxation in the closed interval between two ordered endpoints with
compatible finite-memory certificates, if the reduced state of an exact trajectory
converges to a reduced KKT triple, the first reduced objective gap above its
supporting affine function at that triple tends to zero. -/
theorem first_tilt_tendsto_zero_of_endpoint_certificates {ℓ n₁ n₂ m : ℕ}
    (P : Problem n₁ n₂ m) {β γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ)
    (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) (hβ : 0 < β)
    (z : Trajectory P β γ) (qBar vBar uBar : Fin m → ℝ)
    (hReducedKKT : (P.reduced β).IsKKT qBar vBar uBar)
    (hState : Filter.Tendsto
      (fun k ↦ (P.A.mulVec (z.x k), P.B.mulVec (z.y k) - P.b,
        β⁻¹ • z.multiplier k)) Filter.atTop (nhds (qBar, vBar, uBar))) :
    Filter.Tendsto
      (fun k ↦ (P.reduced β).f (P.A.mulVec (z.x k)) -
        (P.reduced β).f qBar +
          ((dotProduct uBar (P.A.mulVec (z.x k) - qBar) : ℝ) : EReal))
      Filter.atTop (nhds 0) := by
  exact (ADMM.reduced_tilted_values_tendsto_zero P hf hg hKKT hβ
    (cMinus.gamma_pos.trans_le hγMinus) z hReducedKKT
    hState.fst_nhds hState.snd_nhds.fst_nhds hState.snd_nhds.snd_nhds).1

/-- Assume closed proper convex objectives, an original KKT point, and positive
penalty. At a relaxation in the closed interval between two ordered endpoints with
compatible finite-memory certificates, if the reduced state of an exact trajectory
converges to a reduced KKT triple, the second reduced objective gap above its
supporting affine function at that triple tends to zero. -/
theorem second_tilt_tendsto_zero_of_endpoint_certificates {ℓ n₁ n₂ m : ℕ}
    (P : Problem n₁ n₂ m) {β γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ)
    (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) (hβ : 0 < β)
    (z : Trajectory P β γ) (qBar vBar uBar : Fin m → ℝ)
    (hReducedKKT : (P.reduced β).IsKKT qBar vBar uBar)
    (hState : Filter.Tendsto
      (fun k ↦ (P.A.mulVec (z.x k), P.B.mulVec (z.y k) - P.b,
        β⁻¹ • z.multiplier k)) Filter.atTop (nhds (qBar, vBar, uBar))) :
    Filter.Tendsto
      (fun k ↦ (P.reduced β).g (P.B.mulVec (z.y k) - P.b) -
        (P.reduced β).g vBar +
          ((dotProduct uBar ((P.B.mulVec (z.y k) - P.b) - vBar) : ℝ) : EReal))
      Filter.atTop (nhds 0) := by
  exact (ADMM.reduced_tilted_values_tendsto_zero P hf hg hKKT hβ
    (cMinus.gamma_pos.trans_le hγMinus) z hReducedKKT
    hState.fst_nhds hState.snd_nhds.fst_nhds hState.snd_nhds.snd_nhds).2

end ADMM
