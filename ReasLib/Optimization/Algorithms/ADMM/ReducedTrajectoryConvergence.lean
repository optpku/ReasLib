/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ReducedNormalization
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitLimit
public import ReasLib.Optimization.Algorithms.ADMM.ReducedTrajectory
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Convergence from square-summable ADMM residuals

For two closed proper convex objectives with a reduced KKT point, square summability of
the constraint residual implies joint convergence of the two primal blocks and multiplier
for any positive relaxation. The limit satisfies the reduced KKT conditions, the residuals
tend to zero, and the extended-real objective gaps above the limiting supporting planes
also tend to zero. Square summability can be assumed from iterate one or from iterate zero.
-/

public section

open Filter ADMM.ConvergenceProof

namespace ADMM.FiniteMemory.ReducedTrajectory

set_option maxHeartbeats 1000000 in
-- The proof transports several finite-dimensional filter limits and the full EReal conclusion.
/-- For closed proper convex objectives with a reduced KKT point and any positive relaxation,
square summability of the constraint residuals from iterate one gives joint convergence to a
reduced KKT triple, vanishing residuals, and convergence of both multiplier-tilted extended-real
objective differences to zero. -/
theorem hasConvergenceLimits_of_residual_sq_summable {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {f g : (Fin m → ℝ) → EReal} (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u) (z : ReducedTrajectory f g γ)
    (hres : Summable (fun k ↦ coordinateSquare (z.q (k + 1) + z.v (k + 1)))) :
    z.HasConvergenceLimits := by
  obtain ⟨qStar, vStar, uStar, hfeas, hfStar, hgStar⟩ := hKKT
  let φ := reducedNormalizedObjectives f g qStar vStar uStar
  let η : ℕ → Fin m → ℝ := fun k ↦ -(z.v k - vStar)
  let w : ℕ → Fin m → ℝ := fun k ↦ γ⁻¹ • (z.u k - uStar)
  have hdata := reduced_normalized_data hf hg hfStar hgStar
  have hgraph := reduced_normalized_graph hγ.ne' hf hg z.q z.v z.u
    qStar vStar uStar hfeas z.recurrence z.first z.second
  have hnres : Summable (fun k ↦ coordinateSquare (w (k + 1) - w k)) := by
    apply hres.congr
    intro k
    rw [show w (k + 1) - w k = z.q (k + 1) + z.v (k + 1) from
      scaled_multiplier_difference hγ.ne' z.q z.v z.u uStar z.recurrence k]
  obtain ⟨ηBar, wBar, hη, hw, _⟩ := reduced_converges_of_residual_summable hγ
    φ η w hdata.1 hdata.2 hgraph hnres
  have hv : Tendsto z.v atTop (nhds (vStar - ηBar)) := by
    have hc : Tendsto (fun _ : ℕ ↦ vStar) atTop (nhds vStar) := tendsto_const_nhds
    have h := hc.sub hη
    convert h using 1
    funext k
    dsimp only [η]
    module
  have hu : Tendsto z.u atTop (nhds (γ • wBar + uStar)) := by
    have h := (hw.const_smul γ).add_const uStar
    simpa only [w, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, sub_add_cancel] using h
  have hr : Tendsto (fun k ↦ z.q (k + 1) + z.v (k + 1)) atTop (nhds 0) := by
    have h := tendsto_zero_of_coordinateSquare hnres.tendsto_atTop_zero
    simpa only [w, scaled_multiplier_difference hγ.ne' z.q z.v z.u uStar z.recurrence]
      using h
  have hqs : Tendsto (fun k ↦ z.q (k + 1)) atTop (nhds (ηBar - vStar)) := by
    have h := hr.sub (hv.comp (tendsto_add_atTop_nat 1))
    have hlim : (0 : Fin m → ℝ) - (vStar - ηBar) = ηBar - vStar := by module
    simpa only [Function.comp_def, add_sub_cancel_right, hlim] using h
  have hq : Tendsto z.q atTop (nhds (ηBar - vStar)) :=
    (tendsto_add_atTop_iff_nat 1).1 hqs
  have hbar : ReducedIsKKT f g (ηBar - vStar) (vStar - ηBar) (γ • wBar + uStar) :=
    reduced_limit_stationary hf hg hγ.ne' z.recurrence z.first z.second hq hv hu
  have hstate := hq.prodMk_nhds (hv.prodMk_nhds hu)
  have htilt := ReducedTrajectory.tilted_values_tendsto_zero z hbar hstate
  exact ⟨ηBar - vStar, vStar - ηBar, γ • wBar + uStar, hbar, hstate,
    ReducedTrajectory.residual_tendsto_zero z hbar hstate, htilt.1, htilt.2⟩

/-- The natural full residual sequence can be used without discarding its
arbitrary initial term. -/
theorem hasConvergenceLimits_of_full_residual_sq_summable {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {f g : (Fin m → ℝ) → EReal} (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (hKKT : ∃ q v u, ReducedIsKKT f g q v u) (z : ReducedTrajectory f g γ)
    (hres : Summable (fun k ↦ coordinateSquare (z.q k + z.v k))) :
    z.HasConvergenceLimits := by
  have hs : Summable (fun k : ℕ ↦ coordinateSquare (z.q (k + 1) + z.v (k + 1))) :=
    (summable_nat_add_iff (f := fun k ↦ coordinateSquare (z.q k + z.v k)) 1).2 hres
  exact hasConvergenceLimits_of_residual_sq_summable hγ hf hg hKKT z hs

end ADMM.FiniteMemory.ReducedTrajectory
