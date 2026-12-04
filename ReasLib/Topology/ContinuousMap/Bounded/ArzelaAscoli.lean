/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Uniformly convergent subsequences of Lipschitz maps

On a compact pseudometric space, a uniformly bounded sequence of maps into a
proper normed additive group with a common Lipschitz constant has a subsequence
converging uniformly to a bounded continuous function. The Lipschitz bound gives
equicontinuity, and a single compact closed ball contains all the values, so
Arzelà–Ascoli gives compactness of the closure in the uniform topology.
-/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace BoundedContinuousFunction

/-- A uniformly bounded sequence of functions with a common Lipschitz constant on a compact
pseudometric domain and values in a proper normed additive group has a subsequence converging
uniformly to a bounded continuous function, by Arzelà–Ascoli. -/
theorem uniformlyBoundedLipschitzSubsequence
    {K E : Type*} [PseudoMetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E]
    (f : ℕ → K → E) (L : ℝ≥0) (B : ℝ)
    (hlip : ∀ n, LipschitzWith L (f n)) (hbound : ∀ n x, ‖f n x‖ ≤ B) :
    ∃ g : K →ᵇ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n ↦ f (φ n)) g atTop := by
  let F : ℕ → (K →ᵇ E) := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨f n, (hlip n).continuous⟩
  have hequi : Equicontinuous (fun g : range F ↦ (g.1 : K → E)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ L * t)
    · simpa only [Pi.mul_def, mul_zero] using
        (continuous_const.mul continuous_id : Continuous (fun t : ℝ ↦ (L : ℝ) * t)).tendsto 0
    · intro x y g
      obtain ⟨n, hn⟩ := g.property
      rw [← hn]
      exact (hlip n).dist_le_mul x y
  have hrange : ∀ (g : K →ᵇ E) (x : K), g ∈ range F →
      g x ∈ Metric.closedBall (0 : E) B := by
    intro g x hg
    obtain ⟨n, rfl⟩ := hg
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound n x
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E) B) (isCompact_closedBall 0 B)
    (range F) hrange hequi
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  exact ⟨g, φ, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩

end BoundedContinuousFunction
