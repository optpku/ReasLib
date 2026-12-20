/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.Basic

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.Tensor


open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_le
    (g : SmoothRiemannianMetric I M) (s₁ s₂ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integral.L2.SmoothCcTensor g 0 s₁) (T : Integral.L2.SmoothCcTensor g 0 s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                        (I := I) g 0 s₂ l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₁ i S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                        (I := I) g 0 s₂ l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₂ l T‖ ^ 2) := by
  exact exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le g 0 0 s₁ s₂ k

theorem exists_integrated_diagonalProductGrid_twoTerm_pair_le
    (g : SmoothRiemannianMetric I M) (s₁ s₂ k j : ℕ) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧
      ∀ (U W : Integral.L2.SmoothCcTensor g 0 s₁)
        (T₁ T₂ : Integral.L2.SmoothCcTensor g 0 s₂) (Cmid ΛW ΛT : ℝ),
        0 ≤ Cmid → 0 ≤ ΛW → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₁ x (W.toSection x) ≤ ΛW ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T₁.toSection x) ≤ ΛT ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T₂.toSection x) ≤ ΛT ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 s₁ j U).toSection x) ≤
            Cmid * ∑ i ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₁ i W).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - i),
                    (riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                        ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                          (I := I) g 0 s₂ l T₁).toSection x)
                      + riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                        ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                          (I := I) g 0 s₂ l T₂).toSection x))) →
        ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ j U‖ ^ 2 ≤
            Cd * Cmid * ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
                ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
          + Cd * Cmid * ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
                (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                  + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₂ l T₂‖ ^ 2) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  obtain ⟨C, hC0, hsym⟩ :=
    exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_le (I := I) (M := M) g s₁ s₂ k
  refine ⟨2 * C, by positivity, ?_⟩
  intro U W T₁ T₂ Cmid ΛW ΛT hCmid hΛW hΛT hWsup hT₁sup hT₂sup hgrid
  set Wj : ℕ → M → ℝ := fun a x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + a) x
      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₁ a W).toSection x) with hWj
  set T1j : ℕ → M → ℝ := fun b x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + b) x
      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₂ b T₁).toSection x) with hT1j
  set T2j : ℕ → M → ℝ := fun b x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + b) x
      ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₂ b T₂).toSection x) with hT2j
  have hWj_cont : ∀ a, Continuous (Wj a) := fun a => by
    rw [hWj]; exact continuous_riemannianFiberNormSq_section g 0 (s₁ + a) _
  have hT1j_cont : ∀ b, Continuous (T1j b) := fun b => by
    rw [hT1j]; exact continuous_riemannianFiberNormSq_section g 0 (s₂ + b) _
  have hT2j_cont : ∀ b, Continuous (T2j b) := fun b => by
    rw [hT2j]; exact continuous_riemannianFiberNormSq_section g 0 (s₂ + b) _
  have hWj_nn : ∀ a x, 0 ≤ Wj a x := fun a x => by
    rw [hWj]; exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s₁ + a) x _
  have hT1j_nn : ∀ b x, 0 ≤ T1j b x := fun b x => by
    rw [hT1j]; exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s₂ + b) x _
  have hT2j_nn : ∀ b x, 0 ≤ T2j b x := fun b x => by
    rw [hT2j]; exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s₂ + b) x _
  set grid : (ℕ → M → ℝ) → M → ℝ := fun Tj x =>
    ∑ i ∈ Finset.range (k + 1), Wj i x * ∑ l ∈ Finset.range (k + 1 - i), Tj l x with hgridDef
  have hgrid_cont : ∀ Tj : ℕ → M → ℝ, (∀ b, Continuous (Tj b)) → Continuous (grid Tj) := by
    intro Tj hTj; rw [hgridDef]
    exact continuous_finsetSum _ (fun i _ => (hWj_cont i).mul
      (continuous_finsetSum _ (fun l _ => hTj l)))
  have hgrid_int : ∀ Tj : ℕ → M → ℝ, (∀ b, Continuous (Tj b)) → Integrable (grid Tj) μ := by
    intro Tj hTj; rw [hμ]
    exact (hgrid_cont Tj hTj).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUbridge : ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ j U‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
            (I := I) g 0 s₁ j U).toSection x) ∂μ := by
    rw [hμ, DifferentialGeometry.Analysis.Sobolev.norm_sq_eq_integral_riemannianFiberNormSq]
  have hgrid_split : ∀ x,
      (∑ i ∈ Finset.range (k + 1), Wj i x *
          ∑ l ∈ Finset.range (k + 1 - i), (T1j l x + T2j l x)) = grid T1j x + grid T2j x := by
    intro x; rw [hgridDef]; dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_add_distrib, mul_add]
  have hUgrid_int : Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
            (I := I) g 0 s₁ j U).toSection x)) μ := by
    rw [hμ]
    exact (continuous_riemannianFiberNormSq_section g 0 (s₁ + j) _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintU_le : ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
            (I := I) g 0 s₁ j U).toSection x) ∂μ ≤
      Cmid * ((∫ x, grid T1j x ∂μ) + ∫ x, grid T2j x ∂μ) := by
    have hstep : ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
            (I := I) g 0 s₁ j U).toSection x) ∂μ ≤
        ∫ x, Cmid * (grid T1j x + grid T2j x) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun x => ?_))
        (((hgrid_int T1j hT1j_cont).add (hgrid_int T2j hT2j_cont)).const_mul _)
        (Eventually.of_forall (fun x => ?_))
      · exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s₁ + j) x _
      · change riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + j) x
              ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 s₁ j U).toSection x) ≤
            Cmid * (grid T1j x + grid T2j x)
        rw [← hgrid_split x]; exact hgrid x
    refine le_trans hstep (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hgrid_int T1j hT1j_cont) (hgrid_int T2j hT2j_cont)]
  have harm : ∀ (T : Integral.L2.SmoothCcTensor g 0 s₂) (Tj : ℕ → M → ℝ),
      (Tj = fun b x => riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + b) x
          ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
            (I := I) g 0 s₂ b T).toSection x)) →
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T.toSection x) ≤ ΛT ^ 2) →
      ∫ x, grid Tj x ∂μ ≤
        C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
            + ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T‖ ^ 2) := by
    intro T Tj hTjdef hTsup
    have he := hsym W T ΛW ΛT hΛW hΛT hWsup hTsup
    have hgrideq : ∫ x, grid Tj x ∂μ =
        ∫ x, ∑ i ∈ Finset.range (k + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 s₁ i W).toSection x)
              * ∑ l ∈ Finset.range (k + 1 - i),
                  riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + l) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                      (I := I) g 0 s₂ l T).toSection x) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      rw [hgridDef]; dsimp only; rw [hWj, hTjdef]
    rw [hgrideq]
    exact he.2
  have harm1 := harm T₁ T1j hT1j hT₁sup
  have harm2 := harm T₂ T2j hT2j hT₂sup
  rw [hUbridge]
  refine le_trans hintU_le ?_
  have hWsum_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₁ i W‖ ^ 2 := Finset.sum_nonneg
        (fun _ _ => sq_nonneg _)
  have hT1sum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₂ l T₁‖ ^ 2 := Finset.sum_nonneg
        (fun _ _ => sq_nonneg _)
  have hT2sum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
        (I := I) g 0 s₂ l T₂‖ ^ 2 := Finset.sum_nonneg
        (fun _ _ => sq_nonneg _)
  calc Cmid * ((∫ x, grid T1j x ∂μ) + ∫ x, grid T2j x ∂μ)
      ≤ Cmid * ((C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
            + ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2))
          + (C * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
            + ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₂‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add harm1 harm2) hCmid
    _ = Cmid * (C * (2 * (ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2)
            + ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 s₂ l T₂‖ ^ 2))) := by
        rw [Finset.sum_add_distrib]; ring
    _ = (2 * C * Cmid * ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
          + 2 * C * Cmid * ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₂‖ ^ 2))
        - C * Cmid * ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 s₂ l T₂‖ ^ 2) := by ring
    _ ≤ 2 * C * Cmid * ΛT ^ 2 * ∑ i ∈ Finset.range (k + 1),
              ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₁ i W‖ ^ 2
          + 2 * C * Cmid * ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
              (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 s₂ l T₂‖ ^ 2) := by
        have hcross_extra : 0 ≤ C * Cmid * ΛW ^ 2 * ∑ l ∈ Finset.range (k + 1),
            (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
              + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                (I := I) g 0 s₂ l T₂‖ ^ 2) := by
          have : 0 ≤ ∑ l ∈ Finset.range (k + 1),
              (‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂ l T₁‖ ^ 2
                + ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                  (I := I) g 0 s₂ l T₂‖ ^ 2) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          positivity
        linarith

theorem exists_integrated_iteratedCovGrad_antiDiagGrid_topTerm_scaled_le
    (g : SmoothRiemannianMetric I M) (s₁ s₂ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integral.L2.SmoothCcTensor g 0 s₁) (T : Integral.L2.SmoothCcTensor g 0 s₂)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₁ x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 s₂ x (T.toSection x) ≤ ΛT ^ 2) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range k,
              riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₁ i S).toSection x)
                * riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + (k - i)) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂
                      (k - i) T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range k,
              riemannianFiberNormSq (I := I) (M := M) g 0 (s₁ + i) x
                  ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₁ i S).toSection x)
                * riemannianFiberNormSq (I := I) (M := M) g 0 (s₂ + (k - i)) x
                    ((DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad (I := I) g 0 s₂
                      (k - i) T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            t * (ΛT ^ 2 * ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
              (I := I) g 0 s₁ k S‖ ^ 2)
              + C * (1 / t) ^ k *
                (ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad
                    (I := I) g 0 s₂ l T‖ ^ 2) := by
  exact exists_integrated_iteratedCovGrad_antiDiagGrid_topTerm_scaled_le_rs g 0 0 s₁ s₂ k

end DifferentialGeometry.Analysis.Sobolev.Tensor

end
