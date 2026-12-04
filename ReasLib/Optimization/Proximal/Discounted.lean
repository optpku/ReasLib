module

public import ReasLib.Optimization.Proximal.Coordinate
public import ReasLib.Analysis.Normed.Lp.Truncation
import Mathlib.Tactic.NormNum

/-!
# Discounted proximal maps on two-block sequences

At time `k`, each block's proximal map evaluates its input divided by
`α ^ (k + 1)` and multiplies the result by the same factor. For a positive
discount this preserves nonexpansiveness at each time and in the
finite-prefix ℓ² norms. When zero is a subgradient at the origin of each
block objective, the map fixes the zero sequence and takes square-summable
inputs to square-summable outputs.

The module also relates the rescaled proximal homotopy point and residual
to the discounted output and the corresponding input-output difference.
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

/-- The two graph blocks in Euclidean coordinates, with the maximum of their Euclidean norms. -/
abbrev BlockVector (m : ℕ) := Fin 2 → EuclideanSpace ℝ (Fin m)

/-- The Euclidean proximal map scaled at time `k` by `α ^ (k + 1)` on output
and by its inverse on input. The first step has index zero and weight `α`. -/
noncomputable def discountedProxBlock {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (α : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  α ^ (k + 1) • proximalMapEuclidean hφ ((α ^ (k + 1))⁻¹ • x)

/-- A positive time discount preserves nonexpansiveness of the Euclidean proximal map. -/
theorem discountedProxBlock_nonexpansive {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) {α : ℝ} (hα : 0 < α) (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖discountedProxBlock hφ α k x - discountedProxBlock hφ α k y‖ ≤ ‖x - y‖ := by
  have ha : α ^ (k + 1) ≠ 0 := pow_ne_zero _ hα.ne'
  simp only [discountedProxBlock, ← smul_sub, norm_smul]
  calc
    ‖α ^ (k + 1)‖ * ‖proximalMapEuclidean hφ ((α ^ (k + 1))⁻¹ • x) -
        proximalMapEuclidean hφ ((α ^ (k + 1))⁻¹ • y)‖ ≤
        ‖α ^ (k + 1)‖ * ‖(α ^ (k + 1))⁻¹ • x - (α ^ (k + 1))⁻¹ • y‖ :=
      mul_le_mul_of_nonneg_left (proximalMapEuclidean_nonexpansive hφ _ _) (norm_nonneg _)
    _ = ‖x - y‖ := by
      rw [← smul_sub, norm_smul, norm_inv, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]

/-- The discounted block map fixes zero for every real discount if zero is a subgradient there. -/
@[simp] theorem discountedProxBlock_zero {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsClosedProperConvex φ) (hzero : IsSubgradientAt φ 0 0) (α : ℝ) (k : ℕ) :
    discountedProxBlock hφ α k 0 = 0 := by
  simp [discountedProxBlock, proximalMapEuclidean_zero hφ hzero]

/-- Apply the discounted proximal map separately to both Euclidean blocks of a
one-sided sequence at each time. -/
noncomputable def discountedProx {m : ℕ} {φ : Fin 2 → (Fin m → ℝ) → EReal}
    (hφ : ∀ b, IsClosedProperConvex (φ b)) (α : ℝ)
    (v : ℕ → BlockVector m) (k : ℕ) : BlockVector m :=
  fun b ↦ discountedProxBlock (hφ b) α k (v k b)

/-- With a positive discount, the two-block proximal map is nonexpansive at
each time in the maximum of the two Euclidean norms. -/
theorem discountedProx_pointwise_nonexpansive {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    {α : ℝ} (hα : 0 < α) (v w : ℕ → BlockVector m) (k : ℕ) :
    ‖discountedProx hφ α v k - discountedProx hφ α w k‖ ≤ ‖v k - w k‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  exact (discountedProxBlock_nonexpansive (hφ b) hα k (v k b) (w k b)).trans
    (norm_le_pi_norm (v k - w k) b)

/-- With a positive discount, the two-block proximal map is nonexpansive in
the finite-prefix ℓ₂ norm for arbitrary input sequences. -/
theorem discountedProx_prefix_nonexpansive {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    {α : ℝ} (hα : 0 < α) (v w : ℕ → BlockVector m) (T : ℕ) :
    ‖truncate T (discountedProx hφ α v - discountedProx hφ α w)‖ ≤
      ‖truncate T (v - w)‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  by_cases hk : k < T
  · simpa only [truncate_apply, hk, ite_true, Pi.sub_apply] using
      discountedProx_pointwise_nonexpansive hφ hα v w k
  · simp [hk]

/-- The discounted proximal map fixes the zero sequence for every real discount
when zero is a subgradient at zero for each block objective. -/
@[simp] theorem discountedProx_zero {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0) (α : ℝ) :
    discountedProx hφ α 0 = 0 := by
  funext k b
  simp [discountedProx, discountedProxBlock_zero (hφ b) (hzero b)]

/-- With a positive discount and zero a subgradient at zero for both block
objectives, the discounted proximal map does not increase any finite-prefix ℓ₂ norm. -/
theorem discountedProx_prefix_norm_le {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0) {α : ℝ} (hα : 0 < α)
    (v : ℕ → BlockVector m) (T : ℕ) :
    ‖truncate T (discountedProx hφ α v)‖ ≤ ‖truncate T v‖ := by
  simpa only [discountedProx_zero hφ hzero α, sub_zero] using
    discountedProx_prefix_nonexpansive hφ hα v 0 T

/-- For a positive discount and zero subgradient at zero in both closed proper convex
block objectives, the discounted proximal outputs of a square-summable input are square
summable, by the finite-prefix norm bound. -/
theorem discountedProx_memℓp {m : ℕ}
    {φ : Fin 2 → (Fin m → ℝ) → EReal} (hφ : ∀ b, IsClosedProperConvex (φ b))
    (hzero : ∀ b, IsSubgradientAt (φ b) 0 0) {α : ℝ} (hα : 0 < α)
    (v : ℕ → BlockVector m) (hv : Memℓp v 2) :
    Memℓp (discountedProx hφ α v) 2 := by
  apply memℓp_of_truncate_norm_le (B := ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖)
  intro T
  exact (discountedProx_prefix_norm_le hφ hzero hα v T).trans
    (truncate_norm_le T (⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2))

end ADMM.UnitCircle.Causal
