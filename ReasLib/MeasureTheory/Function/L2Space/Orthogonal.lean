/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Orthogonal expansions with scalar L² coefficients

The map u ↦ (t ↦ u(t) • x) factors inner products. For pairwise orthogonal
vectors, arbitrary (even uncountable) sums of these maps are controlled by
the weighted sum of the squared norms of the coefficients.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {P E 𝕜 : Type*} [MeasurableSpace P] {μ : Measure P}
    [RCLike 𝕜] [NormedAddCommGroup E]

section Scalar

variable [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiply a scalar Lᵖ function by a fixed vector. -/
def smulConst (x : E) : Lp 𝕜 p μ →L[𝕜] Lp E p μ :=
  (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ

theorem coeFn_smulConst (x : E) (u : Lp 𝕜 p μ) :
    smulConst x u =ᵐ[μ] fun t => u t • x :=
  (ContinuousLinearMap.toSpanSingleton 𝕜 x).coeFn_compLpL u

theorem compLpL_smulConst (A : E →L[𝕜] 𝕜) (x : E) (u : Lp 𝕜 p μ) :
    A.compLpL p μ (smulConst x u) = A x • u := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (smulConst x u), coeFn_smulConst x u,
    Lp.coeFn_smul (A x) u] with t ht hx hA
  rw [ht, hA, hx, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

end Scalar

variable [InnerProductSpace 𝕜 E] {ι : Type*}

theorem inner_smulConst (x y : E) (u v : Lp 𝕜 2 μ) :
    inner 𝕜 (smulConst x u) (smulConst y v) = inner 𝕜 u v * inner 𝕜 x y := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [coeFn_smulConst x u, coeFn_smulConst y v] with t ht hs
  rw [ht, hs, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ac_rfl

theorem norm_smulConst (x : E) (u : Lp 𝕜 2 μ) :
    ‖smulConst x u‖ = ‖x‖ * ‖u‖ := by
  have h := inner_smulConst x x u u
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_inj] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖x‖ * ‖u‖)).mp
  rw [mul_pow, mul_comm (‖x‖ ^ 2)]
  exact h

/-- Orthogonal modes can be summed without a countability assumption on the index set. -/
theorem summable_smulConst_iff [CompleteSpace E] {x : ι → E}
    (hx : Pairwise fun i j => inner 𝕜 (x i) (x j) = 0) (u : ι → Lp 𝕜 2 μ) :
    Summable (fun i => smulConst (x i) (u i)) ↔
      Summable (fun i => ‖x i‖ ^ 2 * ‖u i‖ ^ 2) := by
  have ho : Pairwise fun i j => inner 𝕜 (smulConst (x i) (u i)) (smulConst (x j) (u j)) = 0 :=
    by intro i j hij; rw [inner_smulConst, hx hij, mul_zero]
  simpa only [norm_smulConst, mul_pow] using ho.summable_iff_norm_sq

theorem compLpL_tsum_smulConst [DecidableEq ι] {x : ι → E} {u : ι → Lp 𝕜 2 μ}
    (hs : Summable (fun i => smulConst (x i) (u i)))
    (A : E →L[𝕜] 𝕜) (j : ι) (hA : ∀ i, A (x i) = if j = i then 1 else 0) :
    A.compLpL 2 μ (∑' i, smulConst (x i) (u i)) = u j := by
  rw [ContinuousLinearMap.map_tsum _ hs, tsum_eq_single j, compLpL_smulConst, hA, ite_eq_left rfl, one_smul]
  intro i hi
  rw [compLpL_smulConst, hA, ite_eq_right (Ne.symm hi), zero_smul]

end MeasureTheory.Lp
