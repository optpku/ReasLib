/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ReducedConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitLimit
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Module

/-!
# Reduced ADMM convergence from finite-memory certificates

For closed proper convex reduced objectives with a KKT point, a finite-memory
certificate gives joint convergence of the two image sequences and the
multiplier to a reduced KKT state. The squared norms of the constraint residual
and the second-image increment are summable from the initial index.

Endpoint certificates with common lag coefficients, weights, and margins
extend these conclusions to every fixed relaxation parameter in the closed
interval. The two tilted extended-real objective gaps also tend to zero at the
same limiting KKT state.
-/

public section

open Filter

namespace ADMM.FiniteMemory.ReducedTrajectory

open ADMM.ConvergenceProof

/-- With closed proper convex reduced objectives and a reduced KKT point, a
finite-memory certificate ensures joint convergence of any reduced trajectory to a KKT state. -/
theorem certificate_tendsto_kkt {ℓ m : ℕ} {γ : ℝ}
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (c : Certificate ℓ γ) (z : ReducedTrajectory f g γ) :
    ∃ qBar vBar uBar, ReducedIsKKT f g qBar vBar uBar ∧
      Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) atTop
        (nhds (qBar, vBar, uBar)) := by
  obtain ⟨qStar, vStar, uStar, hfeas, hfStar, hgStar⟩ := hKKT
  obtain ⟨qBar, vBar, uBar, hq, hv, hu⟩ := reduced_orbit_converges c.gamma_pos hf hg
    z.q z.v z.u qStar vStar uStar hfeas hfStar hgStar
    z.recurrence z.first z.second (Or.inr ⟨ℓ, ⟨c⟩⟩)
  exact ⟨qBar, vBar, uBar,
    reduced_limit_stationary hf hg c.gamma_pos.ne'
      z.recurrence z.first z.second hq hv hu,
    hq.prodMk_nhds (hv.prodMk_nhds hu)⟩

/-- With closed proper convex reduced objectives and a reduced KKT point, a
finite-memory certificate makes the reduced residual and second-image increment
square summable from index zero, including arbitrary initial image values. -/
theorem certificate_square_summable {ℓ m : ℕ} {γ : ℝ}
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (c : Certificate ℓ γ) (z : ReducedTrajectory f g γ) :
    Summable (fun k ↦ ‖z.q k + z.v k‖ ^ 2) ∧
      Summable (fun k ↦ ‖z.v (k + 1) - z.v k‖ ^ 2) := by
  obtain ⟨qStar, vStar, uStar, hfeas, hfStar, hgStar⟩ := hKKT
  let eta := fun k ↦ -(z.v k - vStar)
  let w := fun k ↦ γ⁻¹ • (z.u k - uStar)
  let phi := reducedNormalizedObjectives f g qStar vStar uStar
  have hn := reduced_normalized_graph c.gamma_pos.ne' hf hg z.q z.v z.u
    qStar vStar uStar hfeas z.recurrence z.first z.second
  have hz := (reduced_normalized_data hf hg hfStar hgStar).2
  have hr := finiteMemory_residual_summable c phi eta w hz hn
  have hi := reduced_increment_summable c.gamma_pos eta w
    (generated_pairing_nonneg phi eta w hz hn) hr
  have hrnorm : Summable (fun k ↦ ‖w (k + 1) - w k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ norm_sq_le_coordinateSquare _) hr
  have hinorm : Summable (fun k ↦ ‖eta (k + 1) - eta k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ norm_sq_le_coordinateSquare _) hi
  constructor
  · apply (summable_nat_add_iff 1).1
    apply hrnorm.congr
    intro k
    rw [show w (k + 1) - w k = z.q (k + 1) + z.v (k + 1) from
      scaled_multiplier_difference c.gamma_pos.ne' z.q z.v z.u uStar z.recurrence k]
  · apply hinorm.congr
    intro k
    have heq : eta (k + 1) - eta k = -(z.v (k + 1) - z.v k) := by
      dsimp only [eta]
      module
    rw [heq, norm_neg]

/-- For closed proper convex reduced objectives with a KKT point, endpoint
certificates with common lag data, weights, and margins give a KKT state
limit for every reduced trajectory at a fixed relaxation factor in the closed interval. -/
theorem interval_tendsto_kkt {ℓ m : ℕ} {γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (z : ReducedTrajectory f g γ) :
    ∃ qBar vBar uBar, ReducedIsKKT f g qBar vBar uBar ∧
      Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) atTop
        (nhds (qBar, vBar, uBar)) := by
  exact certificate_tendsto_kkt hf hg hKKT
    (Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
      hLagMinus hLagPlus hOmega hEpsilon hZeta hMu) z

/-- For closed proper convex reduced objectives with a KKT point, endpoint
certificates with common lag data, weights, and margins make the constraint
residual square summable for every reduced trajectory at a fixed relaxation
factor in the closed interval. -/
theorem intervalResidual_sq_summable {ℓ m : ℕ} {γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (z : ReducedTrajectory f g γ) :
    Summable (fun k ↦ ‖z.q k + z.v k‖ ^ 2) := by
  exact (certificate_square_summable hf hg hKKT
    (Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
      hLagMinus hLagPlus hOmega hEpsilon hZeta hMu) z).1

/-- For closed proper convex reduced objectives with a KKT point, endpoint
certificates with common lag data, weights, and margins make the second-image
increments square summable for every reduced trajectory at a fixed relaxation
factor in the closed interval. -/
theorem intervalSecondIncrement_sq_summable {ℓ m : ℕ} {γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (z : ReducedTrajectory f g γ) :
    Summable (fun k ↦ ‖z.v (k + 1) - z.v k‖ ^ 2) := by
  exact (certificate_square_summable hf hg hKKT
    (Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
      hLagMinus hLagPlus hOmega hEpsilon hZeta hMu) z).2

/-- For closed proper convex reduced objectives with a KKT point, endpoint
certificates with common lag data, weights, and margins ensure that every reduced
trajectory at a fixed relaxation factor in the closed interval converges to a
KKT state, has square-summable residuals and second-image increments, and has
both individual extended-real tilted objective gaps tend to zero at that same state. -/
theorem interval_conclusions {ℓ m : ℕ} {γMinus γPlus γ : ℝ}
    (cMinus : Certificate ℓ γMinus) (cPlus : Certificate ℓ γPlus)
    (hEndpoints : γMinus < γPlus) (hγMinus : γMinus ≤ γ) (hγPlus : γ ≤ γPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ)
    {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u)
    (z : ReducedTrajectory f g γ) :
    ∃ qBar vBar uBar, ReducedIsKKT f g qBar vBar uBar ∧
      Tendsto (fun k ↦ (z.q k, z.v k, z.u k)) atTop
        (nhds (qBar, vBar, uBar)) ∧
      Summable (fun k ↦ ‖z.q k + z.v k‖ ^ 2) ∧
      Summable (fun k ↦ ‖z.v (k + 1) - z.v k‖ ^ 2) ∧
      Tendsto (fun k ↦ f (z.q k) - f qBar +
        ((dotProduct uBar (z.q k - qBar) : ℝ) : EReal)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ g (z.v k) - g vBar +
        ((dotProduct uBar (z.v k - vBar) : ℝ) : EReal)) atTop (nhds 0) := by
  let c := Certificate.interpolate cMinus cPlus hEndpoints hγMinus hγPlus
    hLagMinus hLagPlus hOmega hEpsilon hZeta hMu
  obtain ⟨qBar, vBar, uBar, hbar, hstate⟩ := certificate_tendsto_kkt hf hg hKKT c z
  have hs := certificate_square_summable hf hg hKKT c z
  have ht := tilted_values_tendsto_zero z hbar hstate
  exact ⟨qBar, vBar, uBar, hbar, hstate, hs.1, hs.2, ht.1, ht.2⟩

end ADMM.FiniteMemory.ReducedTrajectory
