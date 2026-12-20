/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ReducedNormalization
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ReducedOrbitBounds
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.OrbitCertificate
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Convergence of the reduced ADMM iterates

For two closed proper convex block objectives, a feasible reference pair
with a common supporting subgradient provides a center for the reduced
orbit. For a positive relaxation factor below `3/2` or one admitting
a finite-memory certificate, the normalized state is bounded and its
residuals are square-summable.

Convergence of the normalized state gives limits for the second block and
multiplier in the original coordinates. The vanishing residual gives the
first-block limit, and the two limiting blocks sum to zero.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

open Filter ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- Under the reduced ADMM update laws and a feasible reference point with a
common supporting subgradient, all three sequences converge from arbitrary
initial states in any finite dimension if the positive parameter is below
`3/2` or admits a finite-memory certificate. -/
theorem reduced_orbit_converges {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {f g : (Fin m → ℝ) → EReal} (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (q v u : ℕ → Fin m → ℝ) (qStar vStar uStar : Fin m → ℝ)
    (hfeas : qStar + vStar = 0)
    (hfStar : IsSubgradientAt f (-uStar) qStar)
    (hgStar : IsSubgradientAt g (-uStar) vStar)
    (hrec : ∀ k, u (k + 1) = u k + γ • (q (k + 1) + v (k + 1)))
    (hfirst : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1)))
    (hsecond : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1)))
    (hparameter : γ < 3 / 2 ∨ ∃ ℓ, Nonempty (Certificate ℓ γ)) :
    ∃ qBar vBar uBar, Tendsto q atTop (nhds qBar) ∧
      Tendsto v atTop (nhds vBar) ∧ Tendsto u atTop (nhds uBar) := by
  let φ := reducedNormalizedObjectives f g qStar vStar uStar
  let η : ℕ → Fin m → ℝ := fun k ↦ -(v k - vStar)
  let w : ℕ → Fin m → ℝ := fun k ↦ γ⁻¹ • (u k - uStar)
  have hdata := reduced_normalized_data hf hg hfStar hgStar
  have hgraph := reduced_normalized_graph hγ.ne' hf hg q v u qStar vStar uStar
    hfeas hrec hfirst hsecond
  have hbounds : Summable (fun k ↦ coordinateSquare (w (k + 1) - w k)) ∧
      ∃ C : ℝ, ∀ k, coordinateSquare (η k) + coordinateSquare (w k) ≤ C := by
    rcases hparameter with hsmall | ⟨ℓ, ⟨c⟩⟩
    · exact classical_residual_summable_bounded hγ hsmall φ η w hdata.2 hgraph
    · exact ⟨finiteMemory_residual_summable c φ η w hdata.2 hgraph,
        finiteMemory_state_bounded c φ η w hdata.2 hgraph⟩
  obtain ⟨ηBar, wBar, hη, hw, _⟩ := reduced_converges_of_bounded_summable
    hγ φ η w hdata.1 hdata.2 hgraph hbounds.2 hbounds.1
  have hv : Tendsto v atTop (nhds (vStar - ηBar)) := by
    have hc : Tendsto (fun _ : ℕ ↦ vStar) atTop (nhds vStar) := tendsto_const_nhds
    have h := hc.sub hη
    convert h using 1
    funext k
    dsimp only [η]
    module
  have hu : Tendsto u atTop (nhds (γ • wBar + uStar)) := by
    have h := (hw.const_smul γ).add_const uStar
    simpa only [w, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, sub_add_cancel] using h
  have hr : Tendsto (fun k ↦ q (k + 1) + v (k + 1)) atTop (nhds 0) := by
    have h := tendsto_zero_of_coordinateSquare hbounds.1.tendsto_atTop_zero
    simpa only [w, scaled_multiplier_difference hγ.ne' q v u uStar hrec] using h
  have hqs : Tendsto (fun k ↦ q (k + 1)) atTop (nhds (ηBar - vStar)) := by
    have h := hr.sub (hv.comp (tendsto_add_atTop_nat 1))
    have hlim : (0 : Fin m → ℝ) - (vStar - ηBar) = ηBar - vStar := by module
    simpa only [Function.comp_def, add_sub_cancel_right, hlim] using h
  exact ⟨ηBar - vStar, vStar - ηBar, γ • wBar + uStar,
    (tendsto_add_atTop_iff_nat 1).1 hqs, hv, hu⟩

end ADMM.ConvergenceProof
