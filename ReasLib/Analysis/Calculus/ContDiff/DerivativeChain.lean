/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Continuous differentiability from chains of derivatives

On an open subset of the real line, a chain of continuous functions in
which each member is the derivative of the previous one through order `m`
makes the first function `Cᵐ`. For functions valued in a complete real
normed space, uniform convergence at every order preserves the derivative
relations and hence gives the same regularity for the limiting function.
-/

public section

open Set Filter
open scoped Topology

namespace ReasLib

/-- A chain of consecutive derivatives on an open subset of `ℝ`, continuous through order `m`,
has a `Cᵐ` zeroth component. -/
theorem contDiffOn_of_derivativeChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) (m : ℕ) (g : ℕ → ℝ → E)
    (hcont : ∀ r, r ≤ m → ContinuousOn (g r) s)
    (hderiv : ∀ r, r < m → ∀ x ∈ s, HasDerivAt (g r) (g (r + 1) x) x) :
    ContDiffOn ℝ m (g 0) s := by
  induction m generalizing g with
  | zero =>
      exact contDiffOn_zero.mpr (hcont 0 le_rfl)
  | succ m ih =>
      have hnext : ContDiffOn ℝ m (g 1) s := by
        apply ih (fun r ↦ g (r + 1))
        · intro r hr
          exact hcont (r + 1) (Nat.succ_le_succ hr)
        · intro r hr x hx
          exact hderiv (r + 1) (Nat.succ_lt_succ hr) x hx
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact (hderiv 0 (Nat.zero_lt_succ m) x hx).differentiableAt.differentiableWithinAt
      · simp
      · apply hnext.congr
        intro x hx
        exact (hderiv 0 (Nat.zero_lt_succ m) x hx).deriv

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
  apply contDiffOn_of_derivativeChain hs m g
  · intro r hr
    apply (hlim r hr).continuousOn
    exact (Eventually.of_forall (fun n ↦ hcont n r hr)).frequently
  · intro r hr x hx
    apply hasDerivAt_of_tendstoUniformlyOn hs (hlim (r + 1) (Nat.succ_le_of_lt hr))
    · exact Eventually.of_forall (fun n ↦ hderiv n r hr)
    · intro y hy
      exact (hlim r (Nat.le_of_lt hr)).tendsto_at hy
    · exact hx

end ReasLib
