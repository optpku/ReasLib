/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.CompositionJets

/-!
# Product and difference estimates for tensor operator fields

A single composition bound controls both a product and its increment.
For radii bounding the jet norms the exact triangle inequality keeps
the product constant unchanged in the difference estimate.
-/

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem operatorFieldComposition_sub
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g b c) (W₁ W₂ : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g a b c Φ₁ W₁ -
        ccOperatorFieldComp (I := I) (M := M) g a b c Φ₂ W₂ =
      ccOperatorFieldComp (I := I) (M := M) g a b c (Φ₁ - Φ₂) W₁ +
        ccOperatorFieldComp (I := I) (M := M) g a b c Φ₂ (W₁ - W₂) := by
  rw [operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covariantJetNormSq_operatorFieldComposition_le_of_bound
    {g : SmoothRiemannianMetric I M} {a b c k m n : ℕ} {C X Y : ℝ}
    {Φ : SmoothCcTensor g b c} {W : SmoothCcTensor g a b}
    (hC : 0 ≤ C)
    (h : covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤
      C * covariantJetNormSq g m Φ * covariantJetNormSq g n W)
    (hΦ : covariantJetNormSq g m Φ ≤ X) (hW : covariantJetNormSq g n W ≤ Y) :
    covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤ C * X * Y :=
  h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hΦ hC) hW
    (covariantJetNormSq_nonneg (m := n) g W)
    (mul_nonneg hC ((covariantJetNormSq_nonneg (m := m) g Φ).trans hΦ)))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- The two terms in a product difference may have distinct jet orders
on each factor. This includes the H² × H¹ and H¹ × H² estimates. -/
theorem covariantJetNormSq_operatorFieldComposition_sub_le
    {g : SmoothRiemannianMetric I M} {a b c k m n r s : ℕ}
    {C D Xd YT XU Yd : ℝ} {ΦT ΦU : SmoothCcTensor g b c} {WT WU : SmoothCcTensor g a b}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b),
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤
        C * covariantJetNormSq g m Φ * covariantJetNormSq g n W)
    (hr : ∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b),
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤
        D * covariantJetNormSq g r Φ * covariantJetNormSq g s W)
    (hΦd : covariantJetNormSq g m (ΦT - ΦU) ≤ Xd)
    (hWT : covariantJetNormSq g n WT ≤ YT)
    (hΦU : covariantJetNormSq g r ΦU ≤ XU)
    (hWd : covariantJetNormSq g s (WT - WU) ≤ Yd) :
    covariantJetNormSq g k (ccOperatorFieldComp g a b c ΦT WT -
        ccOperatorFieldComp g a b c ΦU WU) ≤ 2 * (C * Xd * YT + D * XU * Yd) := by
  rw [operatorFieldComposition_sub]
  refine (covariantJetNormSq_add_le g k _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add
    (covariantJetNormSq_operatorFieldComposition_le_of_bound hC (hl _ _) hΦd hWT)
    (covariantJetNormSq_operatorFieldComposition_le_of_bound hD (hr _ _) hΦU hWd)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- A weighted estimate for differences of operator products. The same
weight controls both the size and the increment of the right factor.
The increments of the two factors may have independent scales. -/
theorem covariantJetNormSq_operatorFieldComposition_sub_le_weighted
    {g : SmoothRiemannianMetric I M} {a b c k m n : ℕ}
    {C P Q R S W D N : ℝ} {ΦT ΦU : SmoothCcTensor g b c} {WT WU : SmoothCcTensor g a b}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (h : ∀ (Φ : SmoothCcTensor g b c) (X : SmoothCcTensor g a b),
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ X) ≤
        C * covariantJetNormSq g m Φ * covariantJetNormSq g n X)
    (hΦd : covariantJetNormSq g m (ΦT - ΦU) ≤ (P * N) ^ 2)
    (hWT : covariantJetNormSq g n WT ≤ Q * W)
    (hΦU : covariantJetNormSq g m ΦU ≤ R)
    (hWd : covariantJetNormSq g n (WT - WU) ≤ S * (W * D ^ 2)) :
    covariantJetNormSq g k (ccOperatorFieldComp g a b c ΦT WT -
        ccOperatorFieldComp g a b c ΦU WU) ≤
      2 * (C * P ^ 2 * Q + C * R * S) * (W * (D ^ 2 + N ^ 2)) := by
  have hR := (covariantJetNormSq_nonneg (m := m) g ΦU).trans hΦU
  refine (covariantJetNormSq_operatorFieldComposition_sub_le hC hC h h
    hΦd hWT hΦU hWd).trans ?_
  calc
    _ = 2 * (C * P ^ 2 * Q * W * N ^ 2 + C * R * S * W * D ^ 2) := by ring
    _ ≤ 2 * (C * P ^ 2 * Q * W * (D ^ 2 + N ^ 2) +
             C * R * S * W * (D ^ 2 + N ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg D)) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg N)) (by positivity)))
        (by norm_num)
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- A bilinear estimate at any three jet orders controls the increment
with the same constant. -/
theorem covariantJetNormSq_operatorFieldComposition_sub_le_sq
    {g : SmoothRiemannianMetric I M} {a b c k m n : ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hcomp : ∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (X Y : ℝ),
      0 ≤ X → 0 ≤ Y → covariantJetNormSq g m Φ ≤ X ^ 2 → covariantJetNormSq g n W ≤ Y ^ 2 →
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤ (C * X * Y) ^ 2) :
      ∀ (ΦT ΦU : SmoothCcTensor g b c) (WT WU : SmoothCcTensor g a b)
        (FD FB WB WD : ℝ), 0 ≤ FD → 0 ≤ FB → 0 ≤ WB → 0 ≤ WD →
        covariantJetNormSq g m (ΦT - ΦU) ≤ FD ^ 2 → covariantJetNormSq g m ΦU ≤ FB ^ 2 →
        covariantJetNormSq g n WT ≤ WB ^ 2 → covariantJetNormSq g n (WT - WU) ≤ WD ^ 2 →
        covariantJetNormSq g k (ccOperatorFieldComp g a b c ΦT WT -
          ccOperatorFieldComp g a b c ΦU WU) ≤ (C * (FD * WB + FB * WD)) ^ 2 := by
  intro ΦT ΦU WT WU FD FB WB WD hFD hFB hWB hWD hΦD hΦB hWB' hWD'
  rw [operatorFieldComposition_sub, mul_add, ← mul_assoc, ← mul_assoc]
  exact covariantJetNormSq_add_le_sq g (by positivity) (by positivity)
    (hcomp _ _ _ _ hFD hWB hΦD hWB') (hcomp _ _ _ _ hFB hWD hΦB hWD')

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
/-- The same operator norm bounds the product and the two terms of its
difference, with the outer operator in H² and the inner one in Hᵏ. -/
theorem exists_operatorFieldComposition_jet_estimates
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (a b c : ℕ) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (X Y : ℝ),
        0 ≤ X → 0 ≤ Y → covariantJetNormSq g 2 Φ ≤ X ^ 2 → covariantJetNormSq g k W ≤ Y ^ 2 →
        covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤ (C * X * Y) ^ 2) ∧
      ∀ (ΦT ΦU : SmoothCcTensor g b c) (WT WU : SmoothCcTensor g a b)
        (FD FB WB WD : ℝ), 0 ≤ FD → 0 ≤ FB → 0 ≤ WB → 0 ≤ WD →
        covariantJetNormSq g 2 (ΦT - ΦU) ≤ FD ^ 2 → covariantJetNormSq g 2 ΦU ≤ FB ^ 2 →
        covariantJetNormSq g k WT ≤ WB ^ 2 → covariantJetNormSq g k (WT - WU) ≤ WD ^ 2 →
        covariantJetNormSq g k (ccOperatorFieldComp g a b c ΦT WT -
          ccOperatorFieldComp g a b c ΦU WU) ≤ (C * (FD * WB + FB * WD)) ^ 2 := by
  obtain ⟨K, hK, hl, _⟩ := exists_mixed_operatorFieldComposition_jet_bound hDim g a b c hk
  have hsq := Real.sq_sqrt hK
  have hprod : ∀ (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) (X Y : ℝ),
      0 ≤ X → 0 ≤ Y → covariantJetNormSq g 2 Φ ≤ X ^ 2 → covariantJetNormSq g k W ≤ Y ^ 2 →
      covariantJetNormSq g k (ccOperatorFieldComp g a b c Φ W) ≤ (Real.sqrt K * X * Y) ^ 2 := by
    intro Φ W X Y _ _ hΦ hW
    rw [mul_pow, mul_pow, hsq]
    exact covariantJetNormSq_operatorFieldComposition_le_of_bound hK (hl _ _) hΦ hW
  exact ⟨_, Real.sqrt_nonneg K, hprod,
    covariantJetNormSq_operatorFieldComposition_sub_le_sq (Real.sqrt_nonneg _) hprod⟩

end DifferentialGeometry.Analysis.Sobolev
