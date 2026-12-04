/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import ReasLib.Analysis.Calculus.ContDiff.DerivativeChain
public import ReasLib.Analysis.Calculus.IteratedDeriv
public import ReasLib.Analysis.Calculus.ArzelaAscoli

/-!
# Arzelà–Ascoli regularity for invariant-graph limits

A uniformly bounded sequence with a common Lipschitz constant on a compact
pseudometric space has a uniformly convergent subsequence when the target is
proper. On a real interval, bounds on the next derivative give the Lipschitz
estimates needed to apply this compactness argument to derivative jets.

Uniform limits of consecutive derivatives on an open set retain the derivative
relations. In particular, pointwise convergence on a closed interval and
uniform bounds through order `m + 1` imply that the limit is `Cᵐ` on the interior.
-/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace LocalInvariantGraph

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
  exact BoundedContinuousFunction.uniformlyBoundedLipschitzSubsequence f L B hlip hbound

/-- A chain of consecutive derivatives on an open subset of `ℝ`, continuous through order `m`,
has a `Cᵐ` zeroth component. -/
theorem contDiffOn_of_derivativeChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) (m : ℕ) (g : ℕ → ℝ → E)
    (hcont : ∀ r, r ≤ m → ContinuousOn (g r) s)
    (hderiv : ∀ r, r < m → ∀ x ∈ s, HasDerivAt (g r) (g (r + 1) x) x) :
    ContDiffOn ℝ m (g 0) s := by
  exact ReasLib.contDiffOn_of_derivativeChain hs m g hcont hderiv

/-- Uniform limits on an open subset of `ℝ` of continuous coherent derivative jets through
order `m`, with values in a complete real normed space, have a `Cᵐ` zeroth component.
The limit components form the consecutive derivative chain. -/
theorem contDiffOn_of_uniformDerivativeLimits
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set ℝ} (hs : IsOpen s) (m : ℕ)
    (f : ℕ → ℕ → ℝ → E) (g : ℕ → ℝ → E)
    (hcont : ∀ n r, r ≤ m → ContinuousOn (f n r) s)
    (hderiv : ∀ n r, r < m → ∀ x ∈ s,
      HasDerivAt (f n r) (f n (r + 1) x) x)
    (hlim : ∀ r, r ≤ m → TendstoUniformlyOn (fun n ↦ f n r) (g r) atTop s) :
    ContDiffOn ℝ m (g 0) s := by
  exact ReasLib.contDiffOn_of_uniformDerivativeLimits hs m f g hcont hderiv hlim

/-- For a globally `C^(m+1)` function and `r ≤ m`, a bound `B` on the next iterated derivative
on a closed interval makes the `r`-th iterated derivative Lipschitz there with constant `B`. -/
theorem iteratedDerivBoundLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m r : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (hr : r ≤ m) (a b : ℝ) (B : ℝ≥0)
    (hbound : ∀ x ∈ Icc a b, ‖iteratedDeriv (r + 1) f x‖ ≤ B) :
    LipschitzOnWith B (iteratedDeriv r f) (Icc a b) := by
  exact ReasLib.iteratedDerivBoundLipschitz hf hr a b B hbound

/-- For functions into a proper real normed space, uniform bounds on derivatives through
order `m+1` on a closed interval and pointwise convergence there imply a `Cᵐ` limit on its
interior. A simultaneous Arzelà–Ascoli subsequence of the jets through order `m` yields
consecutive derivatives of the limit by uniform convergence. -/
theorem contDiffOn_of_uniformDerivativeBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (m : ℕ) (a b : ℝ) (f : ℕ → ℝ → E) (g : ℝ → E) (B : ℝ≥0)
    (hf : ∀ n, ContDiff ℝ (m + 1 : ℕ) (f n))
    (hbound : ∀ n r, r ≤ m + 1 → ∀ x ∈ Icc a b,
      ‖iteratedDeriv r (f n) x‖ ≤ B)
    (hpoint : ∀ x ∈ Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ContDiffOn ℝ m g (Ioo a b) := by
  exact ReasLib.contDiffOn_of_uniformDerivativeBounds m a b f g B hf hbound hpoint

end LocalInvariantGraph
