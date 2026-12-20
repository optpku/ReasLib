/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem quadTerm_riemannianFiberNormSq_windowGrid_le (g₀ : SmoothRiemannianMetric I M)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (core : SmoothCcTensor g₀ 3 4) (W23 : SmoothCcTensor g₀ 2 3)
    (CA : ℕ → ℝ) (hCA_nn : ∀ j, 0 ≤ CA j) {fr : ℝ} (hfr : 0 ≤ fr)
    (l : ℕ) (x : M)
    (hcore : ∀ n, n ≤ l → riemannianFiberNormSq g₀ 3 (4 + n) x
      ((iteratedCovGrad g₀ 3 4 n core).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2))
    (hW : ∀ m, m ≤ l → riemannianFiberNormSq g₀ 2 (3 + m) x
      ((iteratedCovGrad g₀ 2 3 m W23).toSection x) ≤
      fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2)) :
    riemannianFiberNormSq g₀ 2 (4 + l) x
        ((iteratedCovGrad g₀ 2 4 l
          (ccOperatorFieldComp g₀ 2 3 4 core W23)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) l *
          ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
            fr ^ 3 * CA n * CA m *
              Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1)) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    g₀ l 2 3 4 core W23 x) ?_
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hterm : ∀ n ∈ Finset.range (l + 1),
      riemannianFiberNormSq g₀ 3 (4 + n) x
          ((iteratedCovGrad g₀ 3 4 n core).toSection x) *
        ∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq g₀ 2 (3 + m) x
            ((iteratedCovGrad g₀ 2 3 m W23).toSection x) ≤
      (∑ m ∈ Finset.range (l + 1 - n),
        fr ^ 3 * CA n * CA m *
          Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1)) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h1 := hcore n (by omega)
    have h2 : (∑ m ∈ Finset.range (l + 1 - n),
        riemannianFiberNormSq g₀ 2 (3 + m) x
          ((iteratedCovGrad g₀ 2 3 m W23).toSection x)) ≤
        ∑ m ∈ Finset.range (l + 1 - n),
          fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      exact hW m (by omega)
    have hprod : riemannianFiberNormSq g₀ 3 (4 + n) x
          ((iteratedCovGrad g₀ 3 4 n core).toSection x) *
        (∑ m ∈ Finset.range (l + 1 - n),
          riemannianFiberNormSq g₀ 2 (3 + m) x
            ((iteratedCovGrad g₀ 2 3 m W23).toSection x)) ≤
        (fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2)) *
          ∑ m ∈ Finset.range (l + 1 - n),
            fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) :=
      mul_le_mul h1 h2
        (Finset.sum_nonneg (fun m _ =>
          riemannianFiberNormSq_nonneg g₀ 2 (3 + m) x _))
        (mul_nonneg (mul_nonneg (pow_nonneg hfr 2) (hCA_nn n)) (hwin_nn (n + 2)))
    refine le_trans hprod ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have hww := Combinatorics.antidiagonalTupleGridWindow_mul_le b hb (n + 1) (m + 1)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (n + 1 + (m + 1) + 1) ≤
        Combinatorics.antidiagonalTupleGridWindow b (l + 3) :=
      Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hc_nn : (0 : ℝ) ≤ fr ^ 3 * CA n * CA m :=
      mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m)
    calc (fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2)) *
            (fr * CA m * Combinatorics.antidiagonalTupleGridWindow b (m + 2))
        = (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindow b (n + 2) *
              Combinatorics.antidiagonalTupleGridWindow b (m + 2)) := by ring
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (n + 1 + (m + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hww hc_nn
      _ ≤ (fr ^ 3 * CA n * CA m) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono
              (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg (n + 1) (m + 1)))
            hc_nn
      _ = fr ^ 3 * CA n * CA m *
            Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 3) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (diagonalGridGrowthFactor_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

private lemma orderZeroKernel_sq_le {z Q L : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ Q) (hl : 0 ≤ L)
    (h : Real.sqrt z ≤ 6 * Real.sqrt Q + 2 * Real.sqrt L) :
    z ≤ 108 * Q + 6 * L := by
  calc
    z = Real.sqrt z ^ 2 := (Real.sq_sqrt hz).symm
    _ ≤ (6 * Real.sqrt Q + 2 * Real.sqrt L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ ≤ _ := by
      nlinarith only [sq_nonneg (6 * Real.sqrt Q - Real.sqrt L), Real.sq_sqrt hq, Real.sq_sqrt hl]

omit [SigmaCompactSpace M] in
theorem ricciOrderZeroKernel_grid_uniform {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)).toSection x) ≤
          C l * ∑ k ∈ Finset.range (l + 3),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set CQ : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    ∑ n ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1 - n),
      fr ^ 3 * CA n * CA m *
        Combinatorics.antidiagonalTupleGridWindowMulConst (n + 1) (m + 1) with hCQ_def
  have hCQ_nn : ∀ l, 0 ≤ CQ l := by
    intro l
    simp only [hCQ_def]
    refine mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) l) ?_
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hfr 3) (hCA_nn n)) (hCA_nn m))
      (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg (n + 1) (m + 1))
  set CL : ℕ → ℝ := fun l => fr * CA (l + 1) with hCL_def
  have hCL_nn : ∀ l, 0 ≤ CL l := by
    intro l
    simp only [hCL_def]
    exact mul_nonneg hfr (hCA_nn (l + 1))
  refine ⟨fun l => 108 * CQ l + 6 * CL l,
    fun l => by have := hCQ_nn l; have := hCL_nn l; linarith, ?_⟩
  intro g₀ g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hwin_nn : ∀ w : ℕ, 0 ≤ Combinatorics.antidiagonalTupleGridWindow b w :=
    fun w => Combinatorics.antidiagonalTupleGridWindow_nonneg b hb w
  have hA : ∀ j : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA j * Combinatorics.antidiagonalTupleGridWindow b (j + 2) :=
    fun j => hCA g₀ g₁ P htie hδ_le hδ0 hbound j x
  let w := Combinatorics.antidiagonalTupleGridWindow b (l + 3)
  have hcore : ∀ n, n ≤ l → riemannianFiberNormSq g₀ 3 (4 + n) x
      ((iteratedCovGrad g₀ 3 4 n (connectionDifferenceContravariantInsertionField g₀ g₁)).toSection x) ≤
      fr ^ 2 * CA n * Combinatorics.antidiagonalTupleGridWindow b (n + 2) := by
    intro n _
    refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le
      g₀ g₁ n x).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA n) (by positivity)
  have hquad := riemannianFiberNormSq_iteratedCovGrad_ricciConnectionDifferenceQuadraticKernel_le
    g₀ g₁ l x (Q := CQ l * w) (by
      intro W hW
      refine quadTerm_riemannianFiberNormSq_windowGrid_le g₀ b hb _ W CA hCA_nn hfr l x hcore ?_
      intro m hm
      rw [hW m x, mul_assoc]
      refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContrInsertionInnerField_le
        g₀ g₁ m x).trans ?_
      exact mul_le_mul_of_nonneg_left (hA m) hfr)
  have hgrad : riemannianFiberNormSq g₀ 2 (4 + l) x ((iteratedCovGrad g₀ 2 4 l
      (connectionDifferenceGradContrInsertionField g₀ g₁)).toSection x) ≤ CL l * w := by
    refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceGradContrInsertionField_le
      g₀ g₁ l x).trans ?_
    rw [hCL_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA (l + 1)) hfr
  have hw : 0 ≤ w := hwin_nn _
  rw [add_mul, mul_assoc (108 : ℝ), mul_assoc (6 : ℝ)]
  refine orderZeroKernel_sq_le (riemannianFiberNormSq_nonneg g₀ 2 (4 + l) x _)
    (mul_nonneg (hCQ_nn l) hw) (mul_nonneg (hCL_nn l) hw) ?_
  exact (sqrt_riemannianFiberNormSq_iteratedCovGrad_orderZeroKernel_le g₀ g₁ l x hquad).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgrad) (by norm_num)))

theorem riemannianFiberNormSq_iteratedCovGrad_ricciCometricFourTraceCastG0_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (n : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 4 2 n
              (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)).toSection x) ≤
          C n * ∑ k ∈ Finset.range (n + 1),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x)) k := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  have hSΦ_ex : ∀ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 4 2 q
          (pureTrace g₀ g₀ 2)).toSection x) ≤ K :=
    fun q => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + q)
      (iteratedCovGrad (I := I) g₀ 4 2 q (pureTrace g₀ g₀ 2))
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  set CD : ℕ → ℝ := fun n => diagonalGridGrowthFactor (E := E) n *
    (∑ a ∈ Finset.range (n + 1), SΦ a) *
      (fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) with hCD_def
  have hCD_nn : ∀ n, 0 ≤ CD n := by
    intro n
    simp only [hCD_def]
    exact mul_nonneg (mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) n)
      (Finset.sum_nonneg (fun a _ => hSΦ_nn a)))
      (mul_nonneg (pow_nonneg hfr 3) (Finset.sum_nonneg (fun q _ => hCb_nn q)))
  refine ⟨fun n => 4 * (2 * SΦ n + 2 * CD n),
    fun n => by have := hSΦ_nn n; have := hCD_nn n; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound n x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' P).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  have hone : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
    Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hwin_nn : 0 ≤ Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
    Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (n + 1)
  have hWgrid : ∀ q : ℕ, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
      ((iteratedCovGrad (I := I) g₀ 4 4 q
        (slotInsertEndoCc (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGrid b q := by
    intro q
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x) ?_
    have h2 := hCb g₁ P htie hδ_le hδ0 hbound q x
    calc fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
            ((iteratedCovGrad (I := I) g₀ 1 1 q
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ 3 * (Cb q * Combinatorics.antidiagonalTupleGrid b q) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr 3)
      _ = fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGrid b q := by ring
  have hD : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 (pureTrace g₀ g₀ 2)
          (slotInsertEndoCc (I := I) (M := M) g₀ 3
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) ≤
      CD n * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
      (I := I) (M := M) g₀ n 4 4 2 (pureTrace g₀ g₀ 2)
      (slotInsertEndoCc (I := I) (M := M) g₀ 3
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) x) ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + a) x
            ((iteratedCovGrad (I := I) g₀ 4 2 a
              (pureTrace g₀ g₀ 2)).toSection x) *
          ∑ q ∈ Finset.range (n + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q
                (slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
        SΦ a * ((fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) *
          Combinatorics.antidiagonalTupleGridWindow b (n + 1)) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hsum : (∑ q ∈ Finset.range (n + 1 - a),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
            ((iteratedCovGrad (I := I) g₀ 4 4 q
              (slotInsertEndoCc (I := I) (M := M) g₀ 3
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) ≤
          (fr ^ 3 * ∑ q ∈ Finset.range (n + 1), Cb q) *
            Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
        have h1 : (∑ q ∈ Finset.range (n + 1 - a),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((iteratedCovGrad (I := I) g₀ 4 4 q
                (slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)) ≤
            ∑ q ∈ Finset.range (n + 1 - a),
              fr ^ 3 * Cb q * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_range] at hq
          refine le_trans (hWgrid q) ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg hfr 3) (hCb_nn q))
          exact Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
        refine le_trans h1 ?_
        rw [← Finset.sum_mul, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right ?_ hwin_nn
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) ?_
        intro q _ _
        exact mul_nonneg (pow_nonneg hfr 3) (hCb_nn q)
      refine mul_le_mul (hSΦ a x) hsum
        (Finset.sum_nonneg (fun q _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (4 + q) x _))
        (hSΦ_nn a)
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (diagonalGridGrowthFactor_nonneg (E := E) n)) ?_
    rw [← Finset.sum_mul, hCD_def]
    exact le_of_eq (by ring)
  have hpure : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
      ((iteratedCovGrad (I := I) g₀ 4 2 n
        (pureTrace g₀ g₁ 2)).toSection x) ≤
      (2 * SΦ n + 2 * CD n) * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
    have hxid : (iteratedCovGrad (I := I) g₀ 4 2 n
        (pureTrace g₀ g₁ 2)).toSection x =
        (iteratedCovGrad (I := I) g₀ 4 2 n
          (pureTrace g₀ g₀ 2)).toSection x +
        (iteratedCovGrad (I := I) g₀ 4 2 n
          (ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 (pureTrace g₀ g₀ 2)
            (slotInsertEndoCc (I := I) (M := M) g₀ 3
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x := by
      rw [(pureTrace_split g₀ g₁ 2).trans (add_comm _ _),
        iteratedCovGrad_add, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
        Pi.add_apply]
    rw [hxid]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + n) x _ _) ?_
    have hΦw : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 4 2 n
          (pureTrace g₀ g₀ 2)).toSection x) ≤
        SΦ n * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
      refine le_trans (hSΦ n x) ?_
      exact le_mul_of_one_le_right (hSΦ_nn n) hone
    have hDw := hD
    nlinarith only [hΦw, hDw, hwin_nn, hSΦ_nn n, hCD_nn n]
  refine (riemannianFiberNormSq_iteratedCovGrad_ricciFourTraceCombination_le
    g₀ (pureTrace g₀ g₁ 2) n x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpure (by norm_num)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
