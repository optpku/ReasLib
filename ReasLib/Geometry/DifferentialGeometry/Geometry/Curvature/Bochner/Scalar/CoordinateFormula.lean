/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem sum_g_inner_T_self_eq_invGram_sum
    (g : SmoothRiemannianMetric I M) (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ i : Fin (Module.finrank ℝ E),
      g.inner x (T (B i)) (T (B i)) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            g.inner x (T ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) k))
              (T ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) l)) := by
  classical
  set Hb : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (((g.inner x).comp T).flip.comp T).flip with hHb_def
  have hHb_apply : ∀ z w : TangentSpace I x,
      Hb z w = g.inner x (T z) (T w) := by
    intro z w
    change (((g.inner x).comp T).flip.comp T).flip z w =
      g.inner x (T z) (T w)
    rw [ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply]
  have htrace := orthonormal_basis_bilin_trace (I := I) g x Hb B hB
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        g.inner x (T (B i)) (T (B i))) =
        ∑ i : Fin (Module.finrank ℝ E), Hb (B i) (B i) from
    Finset.sum_congr rfl (fun i _ => (hHb_apply (B i) (B i)).symm)]
  rw [htrace]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hHb_apply]

omit [SigmaCompactSpace M] in
theorem frobeniusSq_grad_vector_eq_chartHessFrobeniusSq
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    frobeniusSqGradVector (I := I) g
        (fun b : M => gradFun (I := I) g f b) x =
      chartHessFrobeniusSq (I := I) g f x := by
  classical
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x with hb_def
  set T : TangentSpace I x →L[ℝ] TangentSpace I x :=
    (LeviCivita (I := I) g).toFun
      (fun b => gradFun (I := I) g f b) x with hT_def
  set B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g x i x with hB_def
  have hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hStep1 : frobeniusSqGradVector (I := I) g
        (fun b => gradFun (I := I) g f b) x =
      ∑ i : Fin (Module.finrank ℝ E),
        g.inner x (T (B i)) (T (B i)) := by
    rw [frobeniusSq_grad_vector_def]
  rw [hStep1]
  rw [sum_g_inner_T_self_eq_invGram_sum (I := I) g x T B hB_orth]
  have hM : chartHessianMatrixIdentity (I := I) g f x :=
    chartHessianMatrixIdentity_holds (I := I) g hf x
  have h_TE_eq : ∀ k n : Fin (Module.finrank ℝ E),
      g.inner x (T (b k)) (b n) =
        chartHessianTensor (I := I) g x f k n x := by
    intro k n
    have h1 : g.inner x (T (b k)) (b n) =
        g.inner x ((LeviCivita (I := I) g).toFun
            (fun b => gradFun (I := I) g f b) x (b k)) (b n) := rfl
    rw [h1]
    rw [abstractHessian_eq_inner_cov_gradFun_extend (I := I) g hf x (b k) (b n)]
    exact hM k n
  have h_g_TT : ∀ k l : Fin (Module.finrank ℝ E),
      g.inner x (T (b k)) (T (b l)) =
        ∑ n : Fin (Module.finrank ℝ E),
          b.repr (T (b l)) n *
            chartHessianTensor (I := I) g x f k n x := by
    intro k l
    have hTl_eq : T (b l) = ∑ n : Fin (Module.finrank ℝ E),
        b.repr (T (b l)) n • b n :=
      (Module.Basis.sum_repr b (T (b l))).symm
    rw [show g.inner x (T (b k)) (T (b l)) =
        g.inner x (T (b k))
          (∑ n : Fin (Module.finrank ℝ E),
            b.repr (T (b l)) n • b n) from
      congrArg (g.inner x (T (b k))) hTl_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [show g.inner x (T (b k)) (b.repr (T (b l)) n • b n) =
        b.repr (T (b l)) n • g.inner x (T (b k)) (b n) from
      (g.inner x (T (b k))).map_smul (b.repr (T (b l)) n) (b n)]
    rw [smul_eq_mul]
    rw [h_TE_eq k n]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            g.inner x (T (b k)) (T (b l))) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            (∑ n : Fin (Module.finrank ℝ E),
              b.repr (T (b l)) n *
                chartHessianTensor (I := I) g x f k n x) from by
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [h_g_TT k l]]
  have h_repr_T_eq : ∀ l n : Fin (Module.finrank ℝ E),
      b.repr (T (b l)) n =
        ∑ m : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x n m *
            g.inner x (T (b l)) (b m) :=
    fun l n => Internal.finBasis_repr_eq_invGram_inner_sum (I := I) g x (T (b l)) n
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            (∑ n : Fin (Module.finrank ℝ E),
              b.repr (T (b l)) n *
                chartHessianTensor (I := I) g x f k n x)) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            (∑ n : Fin (Module.finrank ℝ E),
              (∑ m : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x n m *
                  chartHessianTensor (I := I) g x f l m x) *
                  chartHessianTensor (I := I) g x f k n x) from by
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    refine congrArg (fun y => chartInvGramMatrix (I := I) g x x k l * y) ?_
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [h_repr_T_eq l n]
    rw [show (∑ m : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x n m *
            g.inner x (T (b l)) (b m)) =
        ∑ m : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x n m *
            chartHessianTensor (I := I) g x f l m x from by
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [h_TE_eq l m]]]
  rw [chartHessFrobeniusSq_def]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x k l *
            (∑ n : Fin (Module.finrank ℝ E),
              (∑ m : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x n m *
                  chartHessianTensor (I := I) g x f l m x) *
                  chartHessianTensor (I := I) g x f k n x)) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ n : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x k l *
                chartInvGramMatrix (I := I) g x x n m *
                chartHessianTensor (I := I) g x f l m x *
                chartHessianTensor (I := I) g x f k n x from by
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring]
  have h_swap : (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ n : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x k l *
                chartInvGramMatrix (I := I) g x x n m *
                chartHessianTensor (I := I) g x f l m x *
                chartHessianTensor (I := I) g x f k n x) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ n : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x k l *
                chartInvGramMatrix (I := I) g x x n m *
                chartHessianTensor (I := I) g x f l m x *
                chartHessianTensor (I := I) g x f k n x := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]
  rw [h_swap]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro n _
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

omit [SigmaCompactSpace M] in
theorem bochner_pointwise_grad_normSq_of_boundaryless
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x =
      2 * frobeniusSqGradVector (I := I) g
            (fun b => gradFun (I := I) g f b) x +
        2 * ricciTensor (I := I) g x
              (gradFun (I := I) g f x) (gradFun (I := I) g f x) +
        2 * g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) := by
  have h := bochner_pointwise_abstract_of_smooth (I := I) g hf x
  have hLHS_eq : ΔG (I := I) g ⟨_, (normGradSq_contMDiff (I := I) g hf)⟩ x =
      ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x := rfl
  rw [hLHS_eq] at h
  have h' : ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x =
      2 * (g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x)
            (gradFun (I := I) g f x) +
          ricciTensor (I := I) g x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x) +
          frobeniusSqGradVector (I := I) g
            (fun b => gradFun (I := I) g f b) x) := by
    linarith [h]
  rw [h']
  rw [show g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x)
          (gradFun (I := I) g f x) =
        g.inner x (gradFun (I := I) g f x)
          (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) from
    g.symm x _ _]
  ring

omit [SigmaCompactSpace M] in
theorem bochner_pointwise_concrete_metric
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x =
      2 * chartHessFrobeniusSq (I := I) g f x +
        2 * ricciTensor (I := I) g x
              (gradFun (I := I) g f x) (gradFun (I := I) g f x) +
        2 * g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) := by
  rw [bochner_pointwise_grad_normSq_of_boundaryless (I := I) g hf x]
  rw [frobeniusSq_grad_vector_eq_chartHessFrobeniusSq (I := I) g hf x]

omit [SigmaCompactSpace M] in
theorem chartHessFrobeniusSq_nonneg
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    0 ≤ chartHessFrobeniusSq (I := I) g f x := by
  rw [← frobeniusSq_grad_vector_eq_chartHessFrobeniusSq (I := I) g hf x]
  exact frobeniusSq_grad_vector_nonneg (I := I) g
    (fun b : M => gradFun (I := I) g f b) x

omit [SigmaCompactSpace M] in
theorem bochner_pointwise_half_grad_normSq_of_boundaryless
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (1 / 2 : ℝ) * ΔG (I := I) g ⟨_, (normGradSqFun_contMDiff (I := I) g hf)⟩ x =
      chartHessFrobeniusSq (I := I) g f x +
        ricciTensor (I := I) g x
          (gradFun (I := I) g f x) (gradFun (I := I) g f x) +
        g.inner x (gradFun (I := I) g f x)
          (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) := by
  rw [bochner_pointwise_concrete_metric (I := I) g hf x]
  ring

end Curvature
end Geometry
end DifferentialGeometry
