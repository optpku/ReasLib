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

/-!
# Smooth limits from uniform derivative bounds

For maps into a proper real normed space, pointwise convergence on a closed
interval and uniform bounds on the derivatives of orders zero through `m + 1`
give a `Cᵐ` limit on the interior. Arzelà–Ascoli gives a subsequence for which
the derivatives through order `m` converge uniformly together. The uniform
derivative limit theorem then identifies consecutive derivatives of the limit.
-/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace ReasLib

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
  classical
  let J : ℕ → Icc a b → Fin (m + 1) → E :=
    fun n x i ↦ iteratedDeriv i (f n) x
  have hjetLip : ∀ n, LipschitzWith B (J n) := by
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg B.coe_nonneg dist_nonneg)).2
    intro i
    have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
    have hderivative := iteratedDerivBoundLipschitz (hf n) hi a b B
      (hbound n (i + 1) (Nat.succ_le_succ hi))
    exact hderivative.dist_le_mul x x.property y y.property
  have hjetBound : ∀ n x, ‖J n x‖ ≤ (B : ℝ) := by
    intro n x
    apply (pi_norm_le_iff_of_nonneg B.coe_nonneg).2
    intro i
    exact hbound n i (Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_succ m))
      x x.property
  obtain ⟨v, φ, hφ, hlim⟩ :=
    BoundedContinuousFunction.uniformlyBoundedLipschitzSubsequence J B B hjetLip hjetBound
  let G : ℕ → ℝ → E := fun r x ↦
    if hr : r ≤ m then
      if hx : x ∈ Icc a b then v ⟨x, hx⟩ ⟨r, Nat.lt_succ_of_le hr⟩ else 0
    else 0
  have hjetLimit : ∀ r, r ≤ m →
      TendstoUniformlyOn (fun n ↦ iteratedDeriv r (f (φ n))) (G r) atTop (Ioo a b) := by
    intro r hr
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with n hn
    intro x hx
    have hclosed : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hcoordinate := (dist_le_pi_dist (v ⟨x, hclosed⟩) (J (φ n) ⟨x, hclosed⟩)
      ⟨r, Nat.lt_succ_of_le hr⟩).trans_lt (hn ⟨x, hclosed⟩)
    simpa only [G, dite_eq_left hr, dite_eq_left hclosed, J] using hcoordinate
  have hregular : ContDiffOn ℝ m (G 0) (Ioo a b) := by
    apply contDiffOn_of_uniformDerivativeLimits isOpen_Ioo m
      (fun n r ↦ iteratedDeriv r (f (φ n))) G
    · intro n r hr
      have horder : (r : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by
        exact_mod_cast Nat.le_trans hr (Nat.le_succ m)
      exact ((hf (φ n)).continuous_iteratedDeriv r horder).continuousOn
    · intro n r hr x _
      have horder : (r : WithTop ℕ∞) < (m + 1 : ℕ) := by
        exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_lt hr)
      simpa only [← iteratedDeriv_succ] using
        ((hf (φ n)).differentiable_iteratedDeriv r horder x).hasDerivAt
    · exact hjetLimit
  apply hregular.congr
  intro x hx
  have hsource := (hpoint x (Ioo_subset_Icc_self hx)).comp hφ.tendsto_atTop
  have hjet := (hjetLimit 0 (Nat.zero_le m)).tendsto_at hx
  simpa only [iteratedDeriv_zero] using tendsto_nhds_unique hsource hjet

end ReasLib
