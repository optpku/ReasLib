/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.CovariantDifferentialOperator

/-! # The scalar Laplacian difference on the Sobolev scale

Its two coefficients multiply the Hessian and the first derivative.
Both terms act on the same domain. Their smooth-core formula, uniform
control and restriction to lower orders follow from the corresponding
facts for a covariant differential operator.
-/

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def lapDiffHs
    (q h : SmoothRiemannianMetric I M) (m : ℕ) :
    TensorHs q 0 0 ((m : ℝ) + 2) →L[ℝ]
      TensorHs q 0 0 (m : ℝ) :=
  covariantDifferentialOperatorHs q 0 0 2 m (by norm_num) (scalarTraceCoeff q h) -
    covariantDifferentialOperatorHs q 0 0 1 m (by norm_num) (connTraceCoeff q h)

theorem lapDiffHs_apply_ccTensorToHs
    (q h : SmoothRiemannianMetric I M) (m : ℕ)
    (U : SmoothCcTensor q 0 0) :
    lapDiffHs q h m
        (ccTensorToHs q 0 ((m : ℝ) + 2) U) =
      ccTensorToHs q 0 (m : ℝ)
        (scalarLapDiffCc q h U) := by
  rw [lapDiffHs, sub_apply,
    covariantDifferentialOperatorHs_apply_ccTensorToHs,
    covariantDifferentialOperatorHs_apply_ccTensorToHs, ← ccTensorToHs_sub]
  rfl

/-- Separate bounds on the two coefficient fields suffice. -/
theorem lapDiffHs_coeff_bound (q : SmoothRiemannianMetric I M) (m : ℕ) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧
      ∀ (h : SmoothRiemannianMetric I M) (B₂ B₁ : ℕ → ℝ),
        (∀ i, i ≤ m → 0 ≤ B₂ i) → (∀ i, i ≤ m → 0 ≤ B₁ i) →
        (∀ i, i ≤ m → ∀ x : M, riemannianFiberNormSq q 2 (0 + i) x
          ((iteratedCovGrad q 2 0 i (scalarTraceCoeff q h)).toSection x) ≤ B₂ i) →
        (∀ i, i ≤ m → ∀ x : M, riemannianFiberNormSq q 1 (0 + i) x
          ((iteratedCovGrad q 1 0 i (connTraceCoeff q h)).toSection x) ≤ B₁ i) →
        ‖lapDiffHs q h m‖ ≤
          C₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₂ i) +
          C₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₁ i) := by
  obtain ⟨C₂, hC₂, h₂⟩ := covariantDifferentialOperatorHs_uniform q 0 0 2 m
    (σ := (m : ℝ) + 2) (by norm_num)
  obtain ⟨C₁, hC₁, h₁⟩ := covariantDifferentialOperatorHs_uniform q 0 0 1 m
    (σ := (m : ℝ) + 2) (by norm_num)
  refine ⟨C₂, C₁, hC₂, hC₁, fun h B₂ B₁ hB₂ hB₁ hΦ₂ hΦ₁ => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add
    (h₂ (scalarTraceCoeff q h) B₂ hB₂ hΦ₂) (h₁ (connTraceCoeff q h) B₁ hB₁ hΦ₁))

theorem lapHs_norm_on
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) tau,
        ‖lapDiffHs (g_fam (T : ℝ))
          (g_fam ((T : ℝ) - s)) m‖ ≤ C := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc (0 : ℝ) tau
  let Φ₂ : ℝ → SmoothCcTensor q 2 0 := fun s =>
    scalarTraceCoeff q (g_fam ((T : ℝ) - s))
  let Φ₁ : ℝ → SmoothCcTensor q 1 0 := fun s =>
    connTraceCoeff q (g_fam ((T : ℝ) - s))
  have hback : K ⊆ {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s (by simpa only [K] using hs)
  obtain ⟨B₂, hB₂, hΦ₂⟩ :=
    joint_jet_bdd q 2 0 Φ₂
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₂, K] using
          scalarTrace_rev_on g_fam hG q (T : ℝ) hback)
  obtain ⟨B₁, hB₁, hΦ₁⟩ :=
    joint_jet_bdd q 1 0 Φ₁
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₁, K] using
          connTrace_rev_on g_fam hG q (T : ℝ) hback)
  intro m
  obtain ⟨C₂, C₁, hC₂, hC₁, h⟩ := lapDiffHs_coeff_bound q m
  refine ⟨C₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₂ i) +
    C₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₁ i), by positivity, fun s hs => ?_⟩
  exact h _ B₂ B₁ (fun i _ => hB₂ i) (fun i _ => hB₁ i)
    (fun i _ => hΦ₂ i s hs) (fun i _ => hΦ₁ i s hs)

theorem lapDiffHs_norm
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ‖lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m‖ ≤ C := by
  obtain ⟨τ, hτ, hτ₁, B₂, B₁, hB₂, hB₁, hcoeff⟩ := lapCoeff_slab g_fam hG T
  refine ⟨τ, hτ, hτ₁, fun s hs => (hcoeff s hs).1, fun m => ?_⟩
  obtain ⟨C₂, C₁, hC₂, hC₁, h⟩ := lapDiffHs_coeff_bound (g_fam (T : ℝ)) m
  refine ⟨C₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₂ i) +
    C₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₁ i), by positivity, fun s hs => ?_⟩
  exact h _ B₂ B₁ (fun i _ => hB₂ i) (fun i _ => hB₁ i)
    (fun i _ => (hcoeff s hs).2.1 i) (fun i _ => (hcoeff s hs).2.2 i)

theorem exists_uniform_lapDiffHs_apply_ccTensorToHs
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ m s, s ∈ Set.Icc (0 : ℝ) tau →
        ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
          lapDiffHs (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) m
              (ccTensorToHs (g_fam (T : ℝ)) 0
                ((m : ℝ) + 2) U) =
            ccTensorToHs (g_fam (T : ℝ)) 0 (m : ℝ)
              (scalarLapDiffCc (g_fam (T : ℝ))
                (g_fam ((T : ℝ) - s)) U) := by
  obtain ⟨tau, htau, htau_one, hreg, _hbound⟩ :=
    lapDiffHs_norm g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro m s _hs U
  exact lapDiffHs_apply_ccTensorToHs
    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)) m U

theorem lapDiffHs_small
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (T : ℝ),
      ‖lapDiffHs (g_fam (T : ℝ))
        (g_fam t) m‖ < ε := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  change ∀ᶠ t in 𝓝 (T : ℝ),
    ‖lapDiffHs q (g_fam t) m‖ < ε
  obtain ⟨C₂, C₁, _, _, h⟩ := lapDiffHs_coeff_bound q m
  let R := Real.sqrt ((m + 1 : ℕ) : ℝ)
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt hε ((C₂ + C₁) * R)
  let δ := η ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  have h₂ := scalarTrace_small g_fam hG T m hδ
  have h₁ := connTrace_small g_fam hG T m hδ
  filter_upwards [h₂, h₁] with t ht₂ ht₁
  let B : ℕ → ℝ := fun _ => δ
  have hB : ∀ i, i ≤ m → 0 ≤ B i := fun _ _ => hδ.le
  have ht := h (g_fam t) B B hB hB
    (fun i hi x => (ht₂ i hi x).le) (fun i hi x => (ht₁ i hi x).le)
  have hsqrt : Real.sqrt (∑ i ∈ Finset.range (m + 1), B i) = R * η := by
    simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη.le]
  rw [hsqrt, ← add_mul, ← mul_assoc] at ht
  exact ht.trans_lt hsmall

theorem lapDiffHs_tendsto
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) (m : ℕ) :
    Tendsto
      (fun t : ℝ => lapDiffHs (g_fam (T : ℝ))
        (g_fam t) m)
      (𝓝 (T : ℝ)) (𝓝 0) := by
  refine (NormedAddGroup.tendsto_nhds_zero
    (f := fun t : ℝ => lapDiffHs (g_fam (T : ℝ))
      (g_fam t) m) (l := 𝓝 (T : ℝ))).mpr ?_
  intro ε hε
  exact lapDiffHs_small g_fam hG T m hε

theorem lapHs_inc
    (q h : SmoothRiemannianMetric I M) {n m : ℕ} (hnm : n ≤ m) :
    (tensorHsInclusion
        (g := q) (r := 0) (s := 0)
        (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).comp
      (lapDiffHs q h m) =
    (lapDiffHs q h n).comp
      (tensorHsInclusion
        (g := q) (r := 0) (s := 0)
        (by exact_mod_cast Nat.add_le_add_right hnm 2 :
          (n : ℝ) + 2 ≤ (m : ℝ) + 2)) := by
  have h : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right hnm 2
  apply ContinuousLinearMap.ext
  intro U
  simp only [lapDiffHs, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
  rw [tensorHsInclusion_covariantDifferentialOperatorHs q 0 0 2
      (by norm_num) (by norm_num) hnm h,
    tensorHsInclusion_covariantDifferentialOperatorHs q 0 0 1
      (by norm_num) (by norm_num) hnm h]

theorem lapDiffHs_inc
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ {n m : ℕ} (hnm : n ≤ m) s, s ∈ Set.Icc (0 : ℝ) tau →
        (tensorHsInclusion
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).comp
          (lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m) =
        (lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) n).comp
          (tensorHsInclusion
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by exact_mod_cast Nat.add_le_add_right hnm 2 :
              (n : ℝ) + 2 ≤ (m : ℝ) + 2)) := by
  obtain ⟨tau, htau, htau_one, hreg, _hcore⟩ :=
    exists_uniform_lapDiffHs_apply_ccTensorToHs g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro n m hnm s _hs
  exact lapHs_inc
    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)) hnm

end DifferentialGeometry.Analysis.Spectral

end
