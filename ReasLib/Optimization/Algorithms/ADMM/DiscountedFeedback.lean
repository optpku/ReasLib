module

public import ReasLib.Optimization.Proximal.Discounted
public import ReasLib.Analysis.Normed.Lp.TwoBlockFeedbackRecursion
public import ReasLib.Analysis.Normed.Lp.Feedback
import Mathlib.Tactic.NormNum

/-!
# Stability of discounted proximal feedback

The discounted proximal input is constructed causally for two closed proper
convex blocks. With discount strictly between zero and one and zero
subgradients at the origin, an a priori norm estimate uniform over the
homotopy parameter interval `[0, 1]` gives square-summable input at parameter
one for every square-summable forcing sequence.

The continuation argument uses uniqueness on each finite prefix and a norm
bound for the feedback operator on prefixes.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

@[expose] public section

open scoped ENNReal

namespace ADMM.UnitCircle.Causal

/-- The actual discounted proximal feedback solution, constructed causally
for arbitrary forcing and every homotopy parameter. -/
noncomputable def discountedInput {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (α γ τ : ℝ) (e : ℕ → BlockVector m) : ℕ → BlockVector m :=
  homotopyInput (fun k b ↦ discountedProxBlock (hφ b) α k) α γ τ e

/-- For two closed proper convex block objectives with zero subgradient at zero
and a discount `0 < α < 1`, the causal discounted proximal input is square summable at
homotopy parameter one for every square-summable forcing. The hypothesis is a uniform norm bound
over `[0, 1]` for inputs already known to be square summable. -/
theorem discountedInput_stableAt_one {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (γ : ℝ) {C : ℝ} (hC : 0 < C)
    (hestimate : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ e : lp (fun _ : ℕ ↦ BlockVector m) 2,
      ∀ hv : Memℓp (discountedInput hφ α γ τ e) 2,
        ‖(⟨discountedInput hφ α γ τ e, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ≤
          C * ‖e‖) :
    CausalFeedback.StableAt (discountedInput hφ α γ) 1 := by
  let L := 1 + α + 4 * |γ| * (α / (1 - α))
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (add_nonneg zero_le_one hα0.le)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg γ))
        (div_nonneg hα0.le (sub_pos.mpr hα1).le))
  apply CausalFeedback.stableAt_one
    (fun v ↦ feedbackOperator α γ (discountedProx hφ α v))
    (discountedInput hφ α γ) hC hL
  · intro τ e k
    exact homotopyInput_equation (fun k b ↦ discountedProxBlock (hφ b) α k) α γ τ e k
  · intro τ e T v w hv hw
    exact feedback_prefix_unique (fun k b ↦ discountedProxBlock (hφ b) α k)
      α γ τ e T v w hv hw
  · intro v T
    exact (feedbackOperator_prefix_norm_le hα0.le hα1 γ (discountedProx hφ α v) T).trans
      (mul_le_mul_of_nonneg_left (discountedProx_prefix_norm_le hφ hzero hα0 v T) hL)
  · exact hestimate

end ADMM.UnitCircle.Causal
