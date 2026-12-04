/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Analysis/InnerProductSpace/PositiveLowerBound.lean
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Loewner lower bounds for bounded operators

A bounded real Hilbert space endomorphism with a Loewner lower bound
`m • 1 ≤ H` is positive if `m ≥ 0`. When `m > 0`, the operator is invertible
and satisfies an inverse distance bound with constant `1 / m`. The resulting
trivial kernel and full range give a continuous linear equivalence.
-/

public section

noncomputable section

universe u

open scoped InnerProduct NNReal

namespace ContinuousLinearMap

/-- A nonnegative Loewner lower bound makes a continuous self-endomorphism positive. -/
theorem isPositive_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 ≤ m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) : H.IsPositive := by
  -- Rewrite the order bound as positivity of the residual and add the scalar identity.
  have hpos : (H - m • (1 : E →L[ℝ] E)).IsPositive :=
    (le_def _ _).mp lower
  have hscalar : (m • (1 : E →L[ℝ] E)).IsPositive :=
    isPositive_one.smul_of_nonneg hm
  have hadd := hscalar.add hpos
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hadd

/-- A Loewner lower bound controls the norm of the operator's diagonal inner product. -/
private theorem norm_sq_mul_le_norm_inner_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (lower : m • (1 : E →L[ℝ] E) ≤ H) (x : E) :
    ‖x‖ ^ 2 * m ≤ ‖inner ℝ (H x) x‖ := by
  have hpos : (H - m • (1 : E →L[ℝ] E)).IsPositive :=
    (le_def _ _).mp lower
  have hresidual : 0 ≤ inner ℝ (H x) x - m * ‖x‖ ^ 2 := by
    simpa [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, real_inner_self_eq_norm_sq] using hpos.inner_nonneg_left x
  rw [mul_comm]
  exact (sub_nonneg.mp hresidual).trans (le_abs_self _)

/-- A strict Loewner lower bound gives a quantitative inverse-distance estimate for the operator. -/
theorem antilipschitzWith_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) :
    AntilipschitzWith ((⟨m, hm.le⟩ : ℝ≥0)⁻¹) H := by
  exact antilipschitz_of_forall_le_inner_map H (c := ⟨m, hm.le⟩) hm
    (norm_sq_mul_le_norm_inner_of_loewner_lowerBound lower)

/-- A strict Loewner lower bound makes a continuous self-endomorphism invertible. -/
theorem isUnit_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) : IsUnit H := by
  exact isUnit_of_forall_le_norm_inner_map H (c := ⟨m, hm.le⟩) hm
    (norm_sq_mul_le_norm_inner_of_loewner_lowerBound lower)

/-- A strict Loewner lower bound forces the operator kernel to be trivial. -/
theorem ker_eq_bot_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) : LinearMap.ker (H : E →ₗ[ℝ] E) = ⊥ := by
  have hunit : IsUnit H := isUnit_of_loewner_lowerBound hm lower
  have hbij : Function.Bijective H := H.isUnit_iff_bijective.mp hunit
  exact LinearMap.ker_eq_bot.mpr hbij.1

/-- A strict Loewner lower bound forces the operator range to be all of the space. -/
theorem range_eq_top_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) : LinearMap.range (H : E →ₗ[ℝ] E) = ⊤ := by
  have hunit : IsUnit H := isUnit_of_loewner_lowerBound hm lower
  have hbij : Function.Bijective H := H.isUnit_iff_bijective.mp hunit
  exact LinearMap.range_eq_top.mpr hbij.2

/-- A strict Loewner lower bound packages the operator as a continuous linear equivalence. -/
noncomputable def continuousLinearEquiv_of_loewner_lowerBound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (lower : m • (1 : E →L[ℝ] E) ≤ H) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective H
    (ker_eq_bot_of_loewner_lowerBound hm lower)
    (range_eq_top_of_loewner_lowerBound hm lower)

end ContinuousLinearMap
