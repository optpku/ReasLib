/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Algebra.BigOperators.Tuple
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotPairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.ApplicationJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.SlotExtension.Parallelism
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm.SliceBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis
  coframeS coframeS_apply fiberNormSqComponent
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_zero)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma fiberNormSqComponent_slotExtendFib_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A)
        n e K' J' =
      (if J' 0 = K' 0 then (1 : ℝ) else 0) *
        fiberNormSqComponent (I := I) (M := M) g x r s
          (show TensorRSSpace r s I x from A) n e
          (fun k => K' (Fin.succ k)) (fun k => J' (Fin.succ k)) := by
  classical
  have hcomp : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A)
        n e K' J' =
      Tensor0SSpace.eval
        (slotExtendPointwise (I := I) (M := M) r s x A
          (coframeS (I := I) (M := M) g x (r + 1) e K'))
        (Fin.cons (e (J' 0)) (fun k : Fin s => e (J' (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
          (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
            A)
          n e K' J' =
        Tensor0SSpace.eval
          (slotExtendPointwise (I := I) (M := M) r s x A
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e (J' k)) from rfl]
    congr 1
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]
  rw [hcomp]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r s x A
    (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0))
    (fun k : Fin s => e (J' (Fin.succ k)))]
  have hcurry : (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
        (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0)) =
      (if J' 0 = K' 0 then (1 : ℝ) else 0) •
        coframeS (I := I) (M := M) g x r e (fun k => K' (Fin.succ k)) := by
    apply tensor0SSpace_ext (𝕜 := ℝ) r x
    intro u
    change Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0))) u =
      Tensor0SSpace.eval ((if J' 0 = K' 0 then (1 : ℝ) else 0) •
        coframeS (I := I) (M := M) g x r e (fun k => K' (Fin.succ k))) u
    rw [tensor0S_curry_apply_eval (I := I) (M := M) (n := r)
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 0)) u]
    rw [Tensor0SSpace.eval_eq]
    rw [coframeS_apply (I := I) (M := M) g x (r + 1) e K' (Fin.cons (e (J' 0)) u)]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [horth (K' 0) (J' 0)]
    rw [Tensor0SSpace.eval_smul, smul_eq_mul, Tensor0SSpace.eval_eq]
    rw [coframeS_apply (I := I) (M := M) g x r e (fun k => K' (Fin.succ k)) u]
    by_cases h : K' 0 = J' 0
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm)]
  rw [hcurry, map_smul, Tensor0SSpace.eval_smul, smul_eq_mul]
  congr 1

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma riemannianFiberNormSq_slotExtendFib_eq_frame
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A) =
      (n : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (show TensorRSSpace r s I x from A) := by
  classical
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g (r + 1) (s + 1) x
    (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x A)
    e bse hn hbse horth]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g r s x
    (show TensorRSSpace r s I x from A) e bse hn hbse horth]
  have hcompsq : ∀ (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1) → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1)
          (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
            A)
          n e K' J') ^ 2 =
        (if J' 0 = K' 0 then (1 : ℝ) else 0) *
          (fiberNormSqComponent (I := I) (M := M) g x r s (show TensorRSSpace r s I x from A) n e
            (fun k => K' (Fin.succ k)) (fun k => J' (Fin.succ k))) ^ 2 := by
    intro K' J'
    rw [fiberNormSqComponent_slotExtendFib_eq (I := I) (M := M) g r s x A e horth K' J']
    by_cases h : J' 0 = K' 0
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h]; ring
  rw [Finset.sum_congr rfl (fun K' _ => Finset.sum_congr rfl (fun J' _ => hcompsq K' J'))]
  set comp : (Fin r → Fin n) → (Fin s → Fin n) → ℝ := fun K J =>
    (fiberNormSqComponent (I := I) (M := M) g x r s (show TensorRSSpace r s I x from A) n e K J) ^ 2
    with hcomp_def
  rw [Fintype.sum_fin_cons]
  refine Eq.trans (Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun K _ =>
    show (∑ J' : Fin (s + 1) → Fin n,
      (if J' 0 = k0 then (1 : ℝ) else 0) * comp K (fun k => J' (Fin.succ k))) =
      ∑ J, comp K J from ?_) ?_
  · rw [Fintype.sum_fin_cons, Finset.sum_comm]
    simp [ite_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtendFib_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        (show TensorRSSpace (r + 1) (s + 1) I x from slotExtendPointwise (I := I) (M := M) r s x
          A) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (show TensorRSSpace r s I x from A) := by
  obtain ⟨e, bse, hbse, horth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_orthoFrame_basis_E g x
  exact riemannianFiberNormSq_slotExtendFib_eq_frame (I := I) (M := M) g r s x A e bse rfl hbse horth

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtend_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
        ((slotExtend (I := I) (M := M) g r s Φ).toSection x) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) := by
  rw [slotExtend_toSection (I := I) (M := M) g r s Φ x]
  exact riemannianFiberNormSq_slotExtendFib_eq (I := I) (M := M) g r s x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_covGrad_slotExtend_eq_swap
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (Φ : SmoothCcTensor g r s)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K' : Fin (r + 1) → Fin n) (J' : Fin (s + 1 + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
      fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
          (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) := by
  classical
  have hLHS : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s Φ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
            (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))))
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
          ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
            (slotExtend (I := I) (M := M) g r s Φ)).toSection x) n e K' J' =
        Tensor0SSpace.eval
          ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
            (covGrad (I := I) (M := M) g (r + 1) (s + 1)
              (slotExtend (I := I) (M := M) g r s Φ)).toSection x)
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e (J' k)) from rfl]
    rw [covGrad_toSection_apply_natural (I := I) (M := M) g (r + 1) (s + 1)
      (slotExtend (I := I) (M := M) g r s Φ) x (coframeS (I := I) (M := M) g x (r + 1) e K')
      (fun k => e (J' k))]
    rw [DifferentialGeometry.Analysis.Spectral.tensorCovDerivAt_slotExtend_eq
      (I := I) (M := M) g r s Φ x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0)))]
    rw [show Matrix.vecTail (fun k => e (J' k)) =
        Fin.cons (e (J' 1))
          (fun k : Fin s => e (J' (Fin.succ (Fin.succ k))))
        from by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · change e (J' (Fin.succ 0)) = _
        rw [Fin.cons_zero]; rfl
      · change e (J' (Fin.succ (Fin.succ i))) = _
        rw [Fin.cons_succ]]
    rw [slotExtendFib_apply_natural (I := I) (M := M) r s x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g r s Φ x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))
      (fun k : Fin s => e (J' (Fin.succ (Fin.succ k))))]
  have hRHS : fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
          (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s Φ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J' 0))))
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
            (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))))
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
          ((slotExtend (I := I) (M := M) g r (s + 1)
            (covGrad (I := I) (M := M) g r s Φ)).toSection x) n e K'
            (J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) =
        Tensor0SSpace.eval
          ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
            (slotExtend (I := I) (M := M) g r (s + 1)
              (covGrad (I := I) (M := M) g r s Φ)).toSection x)
            (coframeS (I := I) (M := M) g x (r + 1) e K'))
          (fun k => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) from rfl]
    rw [slotExtend_toSection (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x]
    rw [show (fun k => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
        Fin.cons (e (J' 1))
          (fun k : Fin (s + 1) => e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1)
            (Fin.succ k))) from by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cons_zero, Function.comp_apply]
        rw [Equiv.swap_apply_left]
      · rw [Fin.cons_succ]]
    rw [slotExtendFib_apply_natural (I := I) (M := M) r (s + 1) x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g r s Φ).toSection x)
      (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1))
      (fun k : Fin (s + 1) => e
        ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
    rw [show ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)) :
          Tensor0SSpace r I x) =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
          (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)) from rfl]
    rw [covGrad_toSection_apply_natural (I := I) (M := M) g r s Φ x
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
        (coframeS (I := I) (M := M) g x (r + 1) e K') (e (J' 1)))
      (fun k : Fin (s + 1) => e
        ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
    have hdir : e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ 0)) =
        e (J' 0) := by
      simp only [Function.comp_apply]
      rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
    have htail : (Matrix.vecTail (fun k : Fin (s + 1) =>
          e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))) =
        (fun k : Fin s => e (J' (Fin.succ (Fin.succ k)))) := by
      funext k
      change e ((J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k))) =
        e (J' (Fin.succ (Fin.succ k)))
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact (Fin.succ_ne_zero _)
      · rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    rw [hdir, htail]
  exact hLHS.trans hRHS.symm

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGrad_slotExtend_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_orthoFrame_basis_E g x
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g (r + 1) (s + 1 + 1) x _
    e bse rfl
    hbse horth]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g (r + 1) (s + 1 + 1) x _
    e bse rfl
    hbse horth]
  refine Finset.sum_congr rfl (fun K' _ => ?_)
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Equiv.refl (Fin (Module.finrank ℝ E))))
    (fun J' : Fin (s + 1 + 1) → Fin (Module.finrank ℝ E) =>
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) (Module.finrank ℝ E) e K' J') ^ 2)
    (fun J' : Fin (s + 1 + 1) → Fin (Module.finrank ℝ E) =>
      (fiberNormSqComponent (I := I) (M := M) g x (r + 1) (s + 1 + 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) (Module.finrank ℝ E) e K' J') ^ 2)
    (fun J' => ?_)
  have heqv : (Equiv.arrowCongr (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        (Equiv.refl (Fin (Module.finrank ℝ E)))) J' =
      J' ∘ Equiv.swap (0 : Fin (s + 1 + 1)) 1 := by
    funext a; simp [Equiv.arrowCongr]
  rw [heqv]
  rw [fiberNormSqComponent_covGrad_slotExtend_eq_swap (I := I) (M := M) g r s x Φ e K' J']

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGrad_slotExtend_scale (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1 + 1) x
        ((covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) =
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x
          ((covGrad (I := I) (M := M) g r s Φ).toSection x) := by
  rw [riemannianFiberNormSq_covGrad_slotExtend_eq (I := I) (M := M) g r s Φ x]
  exact riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_slotExtendIter_eq (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∀ (w : ℕ) (Φ : SmoothCcTensor g r s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g (r + w) (s + w) x
          ((slotExtendIter (I := I) (M := M) g r s w Φ).toSection x) =
        (Module.finrank ℝ E : ℝ) ^ w *
          riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) := by
  intro w
  induction w with
  | zero => intro Φ x; simp [slotExtendIter]
  | succ w ih =>
      intro Φ x
      have hrec : slotExtendIter (I := I) (M := M) g r s (w + 1) Φ =
          slotExtend (I := I) (M := M) g (r + w) (s + w)
            (slotExtendIter (I := I) (M := M) g r s w Φ) := rfl
      change riemannianFiberNormSq (I := I) (M := M) g ((r + w) + 1) ((s + w) + 1) x
          ((slotExtendIter (I := I) (M := M) g r s (w + 1) Φ).toSection x) = _
      rw [hrec]
      calc
        _ = (Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g (r + w) (s + w) x
              ((slotExtendIter (I := I) (M := M) g r s w Φ).toSection x) :=
          riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g (r + w) (s + w)
            (slotExtendIter (I := I) (M := M) g r s w Φ) x
        _ = _ := by rw [ih Φ x, pow_succ]; ring

def tensorRSDomDomCongr {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) : TensorRSSpace r s I x :=
  TensorRSSpace.ofCLM
    ((((tensor0SSpaceContinuousLinearEquiv s x).symm.toContinuousLinearMap).comp
        (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ σ).toContinuousLinearEquiv
            : Tensor0SModel s ℝ E ≃L[ℝ] Tensor0SModel s ℝ E).toContinuousLinearMap.comp
          ((tensor0SSpaceContinuousLinearEquiv s x).toContinuousLinearMap))).comp
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T))

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma toModel_rsDomDomCongr_apply {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) (d : Tensor0SSpace r I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from tensorRSDomDomCongr σ T) d) =
      ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)) := by
  rw [tensorRSDomDomCongr, TensorRSSpace.ofCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [Tensor0SSpace.toModel]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rfl

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma rsDomDomCongr_apply_eval {r s : ℕ} {x : M} (σ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) (d : Tensor0SSpace r I x) (v : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorRSDomDomCongr σ T) d) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v (σ k)) := by
  classical
  have hL := toModel_rsDomDomCongr_apply (I := I) (M := M) σ T d
  rw [← Tensor0SSpace.toModel_apply_tangent, hL,
    ContinuousMultilinearMap.domDomCongr_apply,
    Tensor0SSpace.toModel_apply_tangent]

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma rsDomDomCongr_rsDomDomCongr {r s : ℕ} {x : M} (σ τ : Equiv.Perm (Fin s))
    (T : TensorRSSpace r s I x) :
    tensorRSDomDomCongr (I := I) (M := M) σ (tensorRSDomDomCongr (I := I) (M := M) τ T) =
      tensorRSDomDomCongr (I := I) (M := M) (τ.trans σ) T := by
  apply ContinuousLinearMap.ext
  intro d
  apply tensor0SSpace_ext (𝕜 := ℝ) s x
  intro v
  change Tensor0SSpace.eval _ v = Tensor0SSpace.eval _ v
  calc
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorRSDomDomCongr (I := I) (M := M) τ T) d) (fun k => v (σ k)) :=
      rsDomDomCongr_apply_eval (I := I) (M := M) σ
        (tensorRSDomDomCongr (I := I) (M := M) τ T) d v
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v (σ (τ k))) :=
      rsDomDomCongr_apply_eval (I := I) (M := M) τ T d (fun k => v (σ k))
    _ = Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) d)
        (fun k => v ((τ.trans σ) k)) := by rfl
    _ = _ := (rsDomDomCongr_apply_eval (I := I) (M := M) (τ.trans σ) T d v).symm

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma fiberNormSqComponent_rsDomDomCongr {r s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (σ : Equiv.Perm (Fin s)) (T : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x r s (tensorRSDomDomCongr σ T) n e K J =
      fiberNormSqComponent (I := I) (M := M) g x r s T n e K (fun k => J (σ k)) := by
  rw [fiberNormSqComponent, fiberNormSqComponent]
  exact rsDomDomCongr_apply_eval (I := I) (M := M) σ T _ (fun k => e (J k))

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem riemannianFiberNormSq_domDomCongr_covariant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (σ : Equiv.Perm (Fin s)) (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (tensorRSDomDomCongr σ T) =
      riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_orthoFrame_basis_E g x
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g r s x
    (tensorRSDomDomCongr σ T)
    e bse rfl hbse horth]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g r s x T e bse rfl hbse
    horth]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  refine Fintype.sum_equiv
    (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (Module.finrank ℝ E))))
    (fun J => (fiberNormSqComponent (I := I) (M := M) g x r s (tensorRSDomDomCongr σ T)
      (Module.finrank ℝ E) e K J) ^ 2)
    (fun J => (fiberNormSqComponent (I := I) (M := M) g x r s T
      (Module.finrank ℝ E) e K J) ^ 2)
    (fun J => ?_)
  have heqv : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (Module.finrank ℝ E)))) J =
      (fun k => J (σ k)) := by
    funext a; simp [Equiv.arrowCongr]
  rw [heqv]
  rw [fiberNormSqComponent_rsDomDomCongr (I := I) (M := M) g x σ T e K J]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem riemannianFiberNormSq_toSection_heq_congr_rs (g : SmoothRiemannianMetric I M)
    {r a b : ℕ} (h : a = b) {Y : SmoothCcTensor g r a} {Z : SmoothCcTensor g r b}
    (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
theorem covGrad_slotExtend_toSection_rsDomDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) (x : M) :
    (covGrad (I := I) (M := M) g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s Φ)).toSection x =
      tensorRSDomDomCongr (I := I) (M := M) (r := r + 1) (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        ((slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) := by
  classical
  apply ContinuousLinearMap.ext
  intro d
  apply tensor0SSpace_ext (𝕜 := ℝ) (s + 1 + 1) x
  intro m
  refine Eq.trans ?_ (rsDomDomCongr_apply_eval (I := I) (M := M) (r := r + 1)
    (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
    ((slotExtend (I := I) (M := M) g r (s + 1)
      (covGrad (I := I) (M := M) g r s Φ)).toSection x) d m).symm
  change Tensor0SSpace.eval
      ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) d) m =
    Tensor0SSpace.eval
      ((show Tensor0SSpace (r + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s Φ)).toSection x) d)
      (fun k => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k))
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g (r + 1) (s + 1)
    (slotExtend (I := I) (M := M) g r s Φ) x d m]
  rw [DifferentialGeometry.Analysis.Spectral.tensorCovDerivAt_slotExtend_eq
    (I := I) (M := M) g r s Φ x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))]
  rw [show Matrix.vecTail m =
      Fin.cons (m 1) (fun k : Fin s => m (Fin.succ (Fin.succ k))) from by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · change m (Fin.succ 0) = _
      rw [Fin.cons_zero]; rfl
    · change m (Fin.succ (Fin.succ i)) = _
      rw [Fin.cons_succ]]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r s x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      tensorCovDerivAt (I := I) (M := M) g r s Φ x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)))
    d (m 1) (fun k : Fin s => m (Fin.succ (Fin.succ k)))]
  rw [slotExtend_toSection (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) x]
  rw [show (fun k => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
      Fin.cons (m 1) (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))
      from by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Fin.cons_zero]
      rw [Equiv.swap_apply_left]
    · rw [Fin.cons_succ]]
  rw [slotExtendFib_apply_natural (I := I) (M := M) r (s + 1) x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g r s Φ).toSection x)
    d (m 1) (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g r s Φ x
    ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) d (m 1))
    (fun k : Fin (s + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))]
  have hdir : m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (0 : Fin (s + 1)))) = m 0 := by
    rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
  have htail : (Matrix.vecTail (fun k : Fin (s + 1) =>
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ k)))) =
      (fun k : Fin s => m (Fin.succ (Fin.succ k))) := by
    funext k
    change m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k))) =
      m (Fin.succ (Fin.succ k))
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact (Fin.succ_ne_zero _)
    · rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
      exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
  rw [hdir, htail]

private lemma heq_swap_zero_one_of_eq {p q : ℕ} (h : p = q) :
    HEq (Equiv.swap (0 : Fin (p + 1)) 1) (Equiv.swap (0 : Fin (q + 1)) 1) := by
  subst h; rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma succ_step_cast_transposition_eq {r a b : ℕ} (h : a = b)
    (g : SmoothRiemannianMetric I M)
    (P Q : SmoothCcTensor g (r + 1) a) (x : M)
    (sigmaHat swapB : Equiv.Perm (Fin b)) (swapA : Equiv.Perm (Fin a)) (hswap : HEq swapA swapB)
    (hPQ : P.toSection x = tensorRSDomDomCongr (I := I) (M := M) swapA (Q.toSection x)) :
    tensorRSDomDomCongr (I := I) (M := M) sigmaHat
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1) h P).toSection x) =
      tensorRSDomDomCongr (I := I) (M := M) (swapB.trans sigmaHat)
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1) h Q).toSection
          x) := by
  subst h
  rw [eq_of_heq hswap] at hPQ
  simp only [DifferentialGeometry.Analysis.Spectral.castCcTensorRank]
  rw [hPQ, rsDomDomCongr_rsDomDomCongr]

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
lemma exists_iteratedCovGrad_slotExtend_rsDomDomCongr
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((s + 1) + i)),
      ∀ x : M,
        (iteratedCovGrad (I := I) g (r + 1) (s + 1) i
            (slotExtend (I := I) (M := M) g r s Φ)).toSection x =
          tensorRSDomDomCongr (I := I) (M := M) σ
            ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
              (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g r (s + i)
                (iteratedCovGrad (I := I) g r s i Φ))).toSection x) := by
  classical
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, fun x => ?_⟩
      rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
      apply ContinuousLinearMap.ext
      intro d
      apply tensor0SSpace_ext (𝕜 := ℝ) ((s + 1) + 0) x
      intro m
      exact (rsDomDomCongr_apply_eval (I := I) (M := M) (r := r + 1)
        (Equiv.refl (Fin ((s + 1) + 0)))
        ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
          (by omega : (s + 0) + 1 = (s + 1) + 0)
          (slotExtend (I := I) (M := M) g r (s + 0) Φ)).toSection x) d m).symm
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨(Equiv.swap (0 : Fin (((s + 1) + i) + 1)) 1).trans
        (Equiv.Perm.decomposeFin.symm (0, σ)), fun x => ?_⟩
      rw [iteratedCovGrad_succ (I := I) g (r + 1) (s + 1) i (slotExtend (I := I) (M := M) g r s Φ)]
      have hcov : (covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
            (iteratedCovGrad (I := I) g (r + 1) (s + 1) i
              (slotExtend (I := I) (M := M) g r s Φ))).toSection x =
          tensorRSDomDomCongr (I := I) (M := M) (Equiv.Perm.decomposeFin.symm (0, σ))
            ((covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
              (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
                (by omega : (s + i) + 1 = (s + 1) + i)
                (slotExtend (I := I) (M := M) g r (s + i)
                  (iteratedCovGrad (I := I) g r s i Φ)))).toSection x) := by
        apply ContinuousLinearMap.ext
        intro d
        apply Tensor0SSpace.toModel_injective
        apply ContinuousMultilinearMap.ext
        intro w
        let v : Fin (((s + 1) + i) + 1) → TangentSpace I x :=
          fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w j)
        have hmodel := covGrad_rs_toModel_domDomCongr (I := I) (M := M) g
          (r + 1) ((s + 1) + i) σ
          (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
            (by omega : (s + i) + 1 = (s + 1) + i)
            (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
          (iteratedCovGrad (I := I) g (r + 1) (s + 1) i (slotExtend (I := I) (M := M) g r s Φ))
          (fun y d' => by
            have := hσ y
            rw [this]
            exact toModel_rsDomDomCongr_apply (I := I) (M := M) σ _ d') x d v
        have hdomEq := toModel_rsDomDomCongr_apply (I := I) (M := M)
          (Equiv.Perm.decomposeFin.symm (0, σ))
          ((covGrad (I := I) (M := M) g (r + 1) ((s + 1) + i)
            (DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
              (by omega : (s + i) + 1 = (s + 1) + i)
              (slotExtend (I := I) (M := M) g r (s + i)
                (iteratedCovGrad (I := I) g r s i Φ)))).toSection x) d
        have hdom := congrArg (fun F => F
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) hdomEq
        have hv : (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) = w := by
          funext j
          exact ContinuousLinearEquiv.apply_symm_apply
            (tangentSpaceModelContinuousLinearEquiv (I := I) x) (w j)
        rw [hv] at hmodel hdom
        exact hmodel.trans hdom.symm
      refine hcov.trans ?_
      rw [covGrad_castCcTensorRank (I := I) (M := M) g (r + 1)
        (by omega : (s + i) + 1 = (s + 1) + i)
        (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ))]
      rw [iteratedCovGrad_succ (I := I) g r s i Φ]
      exact succ_step_cast_transposition_eq (I := I) (M := M)
        (by omega : (s + i) + 1 + 1 = (s + 1) + i + 1) g
        (covGrad (I := I) (M := M) g (r + 1) (s + i + 1)
          (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
        (slotExtend (I := I) (M := M) g r (s + (i + 1))
          (covGrad (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)))
        x (Equiv.Perm.decomposeFin.symm (0, σ))
        (Equiv.swap (0 : Fin (((s + 1) + i) + 1)) 1)
        (Equiv.swap (0 : Fin (((s + i) + 1) + 1)) 1)
        (heq_swap_zero_one_of_eq (by omega : (s + i) + 1 = (s + 1) + i))
        (covGrad_slotExtend_toSection_rsDomDomCongr (I := I) (M := M) g r (s + i)
          (iteratedCovGrad (I := I) g r s i Φ) x)

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (r + 1) ((s + 1) + i) x
        ((iteratedCovGrad (I := I) g (r + 1) (s + 1) i
          (slotExtend (I := I) (M := M) g r s Φ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) := by
  obtain ⟨σ, hσ⟩ := exists_iteratedCovGrad_slotExtend_rsDomDomCongr (I := I) (M := M) g r s Φ i
  rw [hσ x]
  rw [riemannianFiberNormSq_domDomCongr_covariant (I := I) (M := M) g (r + 1) ((s + 1) + i) x σ
    ((DifferentialGeometry.Analysis.Spectral.castCcTensorRank g (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i)
      (slotExtend (I := I) (M := M) g r (s + i)
        (iteratedCovGrad (I := I) g r s i Φ))).toSection x)]
  rw [← riemannianFiberNormSq_toSection_heq_congr_rs g (by omega : (s + i) + 1 = (s + 1) + i)
    (DifferentialGeometry.Analysis.Spectral.castCcTensorRank_heq g (r + 1)
      (by omega : (s + i) + 1 = (s + 1) + i)
      (slotExtend (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ))).symm x]
  rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ) x]

def diagonalGridGrowthFactor (j : ℕ) : ℝ := (2 * ((Module.finrank ℝ E : ℝ) + 1)) ^ j

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem diagonalGridGrowthFactor_nonneg (j : ℕ) : 0 ≤ diagonalGridGrowthFactor (E := E) j := by
  rw [diagonalGridGrowthFactor]; positivity

private lemma diagonalGrid_step_le (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (cΦ cW : ℕ → ℝ)
    (hcΦ : ∀ i, 0 ≤ cΦ i) (hcW : ∀ l, 0 ≤ cW l) :
    (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) +
        n * ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) ≤
      (n + 1) * ∑ i ∈ Finset.range (j + 1 + 1),
        cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l := by
  classical
  set D : ℝ := ∑ i ∈ Finset.range (j + 1 + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l
    with hD_def
  have hcell_nn : ∀ i, 0 ≤ cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l := by
    intro i; exact mul_nonneg (hcΦ i) (Finset.sum_nonneg (fun l _ => hcW l))
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun i _ => hcell_nn i)
  have hWshift : ∀ m : ℕ, (∑ l ∈ Finset.range m, cW (l + 1)) ≤ ∑ l ∈ Finset.range (m + 1), cW
    l := by
    intro m
    rw [Finset.sum_range_succ' (fun l => cW l) m]
    exact le_add_of_nonneg_right (hcW 0)
  have hA : (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) ≤
    D := by
    rw [hD_def]
    rw [Finset.sum_range_succ' (fun i => cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn 0))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hcΦ (i + 1))
    rw [show j + 1 + 1 - (i + 1) = j + 1 - i from by omega]
  have hB : (∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) ≤
    D := by
    rw [hD_def]
    rw [Finset.sum_range_succ (fun i => cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn (j + 1)))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left ?_ (hcΦ i)
    refine le_trans (hWshift (j + 1 - i)) (le_of_eq ?_)
    rw [show j + 1 - i + 1 = j + 1 + 1 - i from by omega]
  calc (∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l) +
          n * ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
      ≤ D + n * D := by
        refine add_le_add hA ?_
        exact mul_le_mul_of_nonneg_left hB hn
    _ = (n + 1) * D := by ring

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [CompactSpace M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_order_congr (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {n n' : ℕ} (h : n = n') (S : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + n) x
        ((iteratedCovGrad (I := I) g r s n S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + n') x
        ((iteratedCovGrad (I := I) g r s n' S).toSection x) := by
  subst h; rfl

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGrad_zero_arg (g : SmoothRiemannianMetric I M) (r s m : ℕ) :
    iteratedCovGrad (I := I) g r s m (0 : SmoothCcTensor g r s) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iteratedCovGrad_succ, ih, covGrad_zero]

omit [SigmaCompactSpace M] [CompleteSpace E] in
/-- The exact binomial multiplicity controls each term of the iterated
Leibniz formula. Every slot extension costs a factor of the dimension in
the squared norm. -/
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_binomial_le (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∀ (i k m : ℕ), k ≤ i → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (b + k) ((c + i) + m) x
          ((iteratedCovGrad (I := I) g (b + k) (c + i) m
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)).toSection x) ≤
        (i.choose k : ℝ) ^ 2 * (Module.finrank ℝ E : ℝ) ^ k *
          riemannianFiberNormSq (I := I) (M := M) g b (c + ((i - k) + m)) x
            ((iteratedCovGrad (I := I) g b c ((i - k) + m) Φ).toSection x) := by
  intro i
  induction i with
  | zero =>
    intro k m hk x
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero, one_mul, Nat.sub_zero]
    exact (riemannianFiberNormSq_iteratedCovGrad_order_congr g b c (Nat.zero_add m) Φ x).symm.le
  | succ i ih =>
    intro k m hk x
    cases k with
    | zero =>
      rw [operatorFieldApplicationLeibnizPsi_zero_right]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero, one_mul, Nat.sub_zero]
      exact (riemannianFiberNormSq_iteratedCovGrad_comp g b c (i + 1) m Φ x).le
    | succ j =>
      rw [operatorFieldApplicationLeibnizPsi_succ_succ]
      let P := operatorFieldApplicationLeibnizPsi g b c Φ i (j + 1)
      let Q := operatorFieldApplicationLeibnizPsi g b c Φ i j
      let A := if j + 1 < i + 1 then covGrad g (b + (j + 1)) (c + i) P else 0
      let B := slotExtend g (b + j) (c + i) Q
      let X := (Module.finrank ℝ E : ℝ) ^ (j + 1) *
        riemannianFiberNormSq g b (c + (i - j + m)) x
          ((iteratedCovGrad g b c (i - j + m) Φ).toSection x)
      have hx : 0 ≤ X := mul_nonneg (by positivity) (riemannianFiberNormSq_nonneg g _ _ x _)
      let F (T : SmoothCcTensor g (b + (j + 1)) (c + (i + 1))) :=
        riemannianFiberNormSq g (b + (j + 1)) ((c + (i + 1)) + m) x
          ((iteratedCovGrad g (b + (j + 1)) (c + (i + 1)) m T).toSection x)
      have ha : F A ≤ (i.choose (j + 1) : ℝ) ^ 2 * X := by
        dsimp only [F, A]
        split
        · next h =>
            have hrec := ih (j + 1) (1 + m) (by omega) x
            rw [riemannianFiberNormSq_iteratedCovGrad_order_congr g b c
              (show i - (j + 1) + (1 + m) = i - j + m by omega) Φ x, mul_assoc] at hrec
            exact le_trans (riemannianFiberNormSq_iteratedCovGrad_comp g (b + (j + 1)) (c + i)
              1 m P x).le hrec
        · rw [iteratedCovGrad_zero_arg, SmoothCcTensor.toSection_zero]
          change riemannianFiberNormSq g _ _ x 0 ≤ _
          rw [riemannianFiberNormSq_zero]
          positivity
      have hb : F B ≤ (i.choose j : ℝ) ^ 2 * X := by
        refine (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g (b + j) (c + i) Q m x).trans ?_
        refine (mul_le_mul_of_nonneg_left (ih j m (by omega) x) (Nat.cast_nonneg _)).trans_eq ?_
        unfold X
        rw [pow_succ]
        ring
      rw [iteratedCovGrad_add g (b + (j + 1)) (c + (i + 1)) m, SmoothCcTensor.toSection_add]
      refine (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_add_le_sq_sqrt g
        _ _ x _ _).trans ?_
      refine (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)) 2).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        ← add_mul, mul_pow, Real.sq_sqrt hx, Nat.choose_succ_succ, Nat.cast_add]
      rw [riemannianFiberNormSq_iteratedCovGrad_order_congr g b c
        (show i + 1 - (j + 1) + m = i - j + m by omega) Φ x,
        add_comm (i.choose (j + 1) : ℝ), mul_assoc]

private lemma choose_sq_mul_pow_le (d : ℝ) (hd : 0 ≤ d) (i k : ℕ) (hk : k ≤ i) :
    (i.choose k : ℝ) ^ 2 * d ^ k ≤ (2 * (d + 1)) ^ i := by
  have hs : (i.choose k : ℝ) * d ^ k ≤ (d + 1) ^ i := by
    rw [add_pow]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk)))
    simp [mul_comm]
  rw [sq, mul_assoc, mul_pow]
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow i k) hs (by positivity) (by positivity)

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∀ (i k m : ℕ), k ≤ i → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (b + k) ((c + i) + m) x
          ((iteratedCovGrad (I := I) g (b + k) (c + i) m
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i *
          riemannianFiberNormSq (I := I) (M := M) g b (c + ((i - k) + m)) x
            ((iteratedCovGrad (I := I) g b c ((i - k) + m) Φ).toSection x) := by
  intro i k m hk x
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_binomial_le
    g b c Φ i k m hk x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (choose_sq_mul_pow_le _ (Nat.cast_nonneg _) i k hk) (riemannianFiberNormSq_nonneg g _ _ x _)

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldApplication_eq_coeffCorner_add_lower (g : SmoothRiemannianMetric I M)
    (b s : ℕ) (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) :
    iteratedCovGrad (I := I) g 0 s i (operatorFieldApply (I := I) (M := M) g b s Φ W) =
      operatorFieldApply (I := I) (M := M) g b (s + i) (iteratedCovGrad (I := I) g b s i Φ) W +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
            (iteratedCovGrad (I := I) g 0 b (k + 1) W) := by
  rw [iteratedCovGrad_operatorFieldApply_eq (I := I) (M := M) g b s Φ W i]
  rw [Finset.sum_range_succ' (fun k =>
    ccOperatorFieldComp (I := I) (M := M) g 0 (b + k) (s + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i k)
      (iteratedCovGrad (I := I) g 0 b k W)) i]
  have hf0 : ccOperatorFieldComp (I := I) (M := M) g 0 (b + 0) (s + i)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i 0)
      (iteratedCovGrad (I := I) g 0 b 0 W) =
      operatorFieldApply (I := I) (M := M) g b (s + i) (iteratedCovGrad (I := I) g b s i Φ) W := by
    rw [operatorFieldApplicationLeibnizPsi_zero_right (I := I) (M := M) g b s Φ i]
    exact operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g b (s + i)
      (iteratedCovGrad (I := I) g b s i Φ) W
  rw [hf0]
  exact add_comm _ _

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplication_coeffLower_le (g : SmoothRiemannianMetric I M)
    (b s : ℕ) (Φ : SmoothCcTensor g b s) (W : SmoothCcTensor g 0 b) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
            (iteratedCovGrad (I := I) g 0 b (k + 1) W)).toSection x) ≤
      (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
        ∑ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g b (s + (i - (k + 1))) x
              ((iteratedCovGrad (I := I) g b s (i - (k + 1)) Φ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g 0 (b + (k + 1)) x
              ((iteratedCovGrad (I := I) g 0 b (k + 1) W).toSection x) := by
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 (s + i) x
    (Finset.range i) (fun k =>
      (ccOperatorFieldComp (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
        (iteratedCovGrad (I := I) g 0 b (k + 1) W)).toSection x)) ?_
  rw [Finset.card_range, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk_le : k + 1 ≤ i := by
    simp only [Finset.mem_range] at hk
    omega
  rw [operatorFieldComposition_toSection (I := I) (M := M) g 0 (b + (k + 1)) (s + i)
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b s Φ i (k + 1))
    (iteratedCovGrad (I := I) g 0 b (k + 1) W) x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g 0 (b + (k + 1))
    (s + i) x _ _) ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + (k + 1)) x _)
  exact riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g b s Φ i (k + 1) 0 hk_le x

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
theorem iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (g : SmoothRiemannianMetric I M)
    (p a b : ℕ) (Θ : SmoothCcTensor g a b) (X : SmoothCcTensor g p a) (i : ℕ) :
    iteratedCovGrad (I := I) g p b i (ccOperatorFieldComp (I := I) (M := M) g p a b Θ X) =
      ccOperatorFieldComp (I := I) (M := M) g p (a + i) (b + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i i)
          (iteratedCovGrad (I := I) g p a i X) +
        ∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
            (iteratedCovGrad (I := I) g p a k X) := by
  rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g p a b Θ X i]
  rw [Finset.sum_range_succ]
  exact add_comm _ _

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_operatorFieldComposition_argLower_le (g : SmoothRiemannianMetric I M)
    (p a b : ℕ) (Θ : SmoothCcTensor g a b) (X : SmoothCcTensor g p a) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g p (b + i) x
        ((∑ k ∈ Finset.range i,
          ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
            (iteratedCovGrad (I := I) g p a k X)).toSection x) ≤
      (i : ℝ) * diagonalGridGrowthFactor (E := E) i *
        ∑ k ∈ Finset.range i,
          riemannianFiberNormSq (I := I) (M := M) g a (b + (i - k)) x
              ((iteratedCovGrad (I := I) g a b (i - k) Θ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g p (a + k) x
              ((iteratedCovGrad (I := I) g p a k X).toSection x) := by
  rw [SmoothCcTensor.toSection_sum_apply]
  refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g p (b + i) x
    (Finset.range i) (fun k =>
      (ccOperatorFieldComp (I := I) (M := M) g p (a + k) (b + i)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
        (iteratedCovGrad (I := I) g p a k X)).toSection x)) ?_
  rw [Finset.card_range, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk_le : k ≤ i := by
    simp only [Finset.mem_range] at hk
    omega
  rw [operatorFieldComposition_toSection (I := I) (M := M) g p (a + k) (b + i)
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g a b Θ i k)
    (iteratedCovGrad (I := I) g p a k X) x]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g p (a + k)
    (b + i) x _ _) ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g p (a + k) x _)
  have hbound := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g a b Θ i k 0
    hk_le x
  rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g a b
    (show (i - k) + 0 = i - k from by omega) Θ x] at hbound
  exact hbound

/-- Adding one matching slot leaves the Euclidean operator bound unchanged.
The extension acts independently on each slice with fixed leading index. -/
private theorem sum_sq_matrix_action_cons_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b c : ℕ} {κ : ℝ} (A : (Fin b → ι) → (Fin c → ι) → ℝ)
    (hA : ∀ V : (Fin b → ι) → ℝ, (∑ J, (∑ P, V P * A P J) ^ 2) ≤ κ * (∑ P, (V P) ^ 2))
    (W : (Fin (b + 1) → ι) → ℝ) :
    (∑ J : Fin (c + 1) → ι, (∑ P, W P * ((if J 0 = P 0 then (1 : ℝ) else 0) *
       A (fun i => P i.succ) (fun j => J j.succ))) ^ 2) ≤ κ * ∑ P, (W P) ^ 2 := by
  have hrow (J : Fin (c + 1) → ι) :
      (∑ P, W P * ((if J 0 = P 0 then (1 : ℝ) else 0) *
         A (fun i => P i.succ) (fun j => J j.succ))) =
      ∑ P, W (Fin.cons (J 0) P) * A P (fun j => J j.succ) := by
    rw [Fintype.sum_fin_cons, Finset.sum_comm]
    simp [ite_mul, mul_ite]
  simp_rw [hrow]
  rw [Fintype.sum_fin_cons, Fintype.sum_fin_cons (n := b) (fun P => W P ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hA (fun P => W (Fin.cons i P))


omit [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
/-- An operator bound in an orthonormal frame passes to composition with
every iterated slot extension, without a dimension factor for the new slots. -/
theorem riemannianFiberNormSq_comp_slotExtendIter_le_of_frame
    (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i, bse i = e i)
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (p b c i : ℕ) (Φ : SmoothCcTensor g b c) (U : SmoothCcTensor g p (b + i))
    (κ : ℝ)
    (hΦ : ∀ V : (Fin b → Fin n) → ℝ,
      (∑ L, (∑ Q, V Q * fiberNormSqComponent g x b c (Φ.toSection x) n e Q L) ^ 2) ≤
        κ * ∑ Q, (V Q) ^ 2) :
    riemannianFiberNormSq g p (c + i) x
        ((ccOperatorFieldComp g p (b + i) (c + i) (slotExtendIter g b c i Φ) U).toSection x) ≤
      κ * riemannianFiberNormSq g p (b + i) x (U.toSection x) := by
  have hslot (j : ℕ) (V : (Fin (b + j) → Fin n) → ℝ) :
      (∑ J, (∑ P, V P * fiberNormSqComponent g x (b + j) (c + j)
        ((slotExtendIter g b c j Φ).toSection x) n e P J) ^ 2) ≤ κ * ∑ P, (V P) ^ 2 := by
    induction j with
    | zero => exact hΦ V
    | succ j ih =>
      let A := (slotExtendIter g b c j Φ).toSection x
      refine le_trans (le_of_eq ?_) (sum_sq_matrix_action_cons_le
        (fiberNormSqComponent g x (b + j) (c + j) A n e) ih V)
      refine Finset.sum_congr rfl fun J _ => congrArg (· ^ 2) ?_
      refine Finset.sum_congr rfl fun P _ => congrArg (V P * ·) ?_
      exact fiberNormSqComponent_slotExtendFib_eq g (b + j) (c + j) x
        (show Tensor0SSpace (b + j) I x →L[ℝ] Tensor0SSpace (c + j) I x from A)
        e horth P J
  rw [operatorFieldComposition_toSection,
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g p (c + i) x _ e bse hn hbse horth,
    riemannianFiberNormSq_eq_sum_component_sq_of_basis g p (b + i) x _ e bse hn hbse horth,
    Finset.mul_sum]
  simp_rw [fiberNormSqComponent_comp g p (b + i) (c + i) x
    ((slotExtendIter g b c i Φ).toSection x) (U.toSection x) e bse hbse horth]
  exact Finset.sum_le_sum fun K _ => hslot i (fiberNormSqComponent g x p (b + i) (U.toSection x) n e K)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
/-- The same Hilbert–Schmidt bound controls every slot extension. -/
theorem riemannianFiberNormSq_comp_slotExtendIter_le (g : SmoothRiemannianMetric I M)
    (p b c i : ℕ) (Φ : SmoothCcTensor g b c) (U : SmoothCcTensor g p (b + i)) (x : M) :
    riemannianFiberNormSq g p (c + i) x
        ((ccOperatorFieldComp g p (b + i) (c + i) (slotExtendIter g b c i Φ) U).toSection x) ≤
      riemannianFiberNormSq g b c x (Φ.toSection x) *
        riemannianFiberNormSq g p (b + i) x (U.toSection x) := by
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum g b c x
  refine riemannianFiberNormSq_comp_slotExtendIter_le_of_frame g x e bse hn hbse horth
    p b c i Φ U _ fun V => ?_
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g b c x _ e bse hn hbse horth]
  simpa only [Real.norm_eq_abs, sq_abs] using
    sum_norm_sq_matrix_action_le V (fiberNormSqComponent g x b c (Φ.toSection x) n e)

omit [BoundarylessManifold I M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (g : SmoothRiemannianMetric I M)
    (p b c : ℕ) (Φ : SmoothCcTensor g b c) (i : ℕ)
    (U : SmoothCcTensor g p (b + i)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g p (c + i) x
        ((ccOperatorFieldComp (I := I) (M := M) g p (b + i) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) U).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g p (b + i) x (U.toSection x) := by
  rw [operatorFieldApplicationLeibnizPsi_diag]
  exact riemannianFiberNormSq_comp_slotExtendIter_le g p b c i Φ U x

omit [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
    (g : SmoothRiemannianMetric I M) :
    ∀ (j p a b : ℕ) (Φ : SmoothCcTensor g a b) (W : SmoothCcTensor g p a) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g p (b + j) x
          ((iteratedCovGrad (I := I) g p b j
            (ccOperatorFieldComp (I := I) (M := M) g p a b Φ W)).toSection x) ≤
        diagonalGridGrowthFactor (E := E) j *
          ∑ i ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
                ((iteratedCovGrad (I := I) g a b i Φ).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i),
                riemannianFiberNormSq (I := I) (M := M) g p (a + l) x
                  ((iteratedCovGrad (I := I) g p a l W).toSection x) := by
  intro j
  induction j with
  | zero =>
      intro p a b Φ W x
      rw [iteratedCovGrad_zero, diagonalGridGrowthFactor, pow_zero, one_mul]
      rw [Finset.sum_range_one, Finset.sum_range_one, iteratedCovGrad_zero, iteratedCovGrad_zero]
      simp only [Nat.add_zero]
      rw [operatorFieldComposition_toSection (I := I) (M := M) g p a b Φ W x]
      have h := riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g p a b x
        (show TensorRSSpace a b I x from Φ.toSection x)
        (show TensorRSSpace p a I x from W.toSection x)
      simpa using h
  | succ j ih =>
      intro p a b Φ W x
      classical
      rw [← riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g p b j
        (ccOperatorFieldComp (I := I) (M := M) g p a b Φ W) x]
      rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g p a b Φ W]
      rw [iteratedCovGrad_add]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g p ((b + 1) + j) x
        ((iteratedCovGrad (I := I) g p (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g p a (b + 1)
            (covGrad (I := I) (M := M) g a b Φ) W)).toSection x)
        ((iteratedCovGrad (I := I) g p (b + 1) j
          (ccOperatorFieldComp (I := I) (M := M) g p (a + 1) (b + 1)
            (slotExtend (I := I) (M := M) g a b Φ)
            (covGrad (I := I) (M := M) g p a W))).toSection x)) ?_
      set cΦ : ℕ → ℝ := fun i => riemannianFiberNormSq (I := I) (M := M) g a (b + i) x
        ((iteratedCovGrad (I := I) g a b i Φ).toSection x) with hcΦ_def
      set cW : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g p (a + l) x
        ((iteratedCovGrad (I := I) g p a l W).toSection x) with hcW_def
      have hcΦ_nn : ∀ i, 0 ≤ cΦ i := fun i =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g a (b + i) x _
      have hcW_nn : ∀ l, 0 ≤ cW l := fun l =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g p (a + l) x _
      have hGj_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) j := diagonalGridGrowthFactor_nonneg (E := E) j
      have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
      have hTermA : riemannianFiberNormSq (I := I) (M := M) g p ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g p (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g p a (b + 1)
                (covGrad (I := I) (M := M) g a b Φ) W)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l := by
        refine le_trans (ih p a (b + 1) (covGrad (I := I) (M := M) g a b Φ) W x) ?_
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) hGj_nn
        rw [hcΦ_def]
        dsimp only
        rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g a b i Φ x]
      have hTermB : riemannianFiberNormSq (I := I) (M := M) g p ((b + 1) + j) x
            ((iteratedCovGrad (I := I) g p (b + 1) j
              (ccOperatorFieldComp (I := I) (M := M) g p (a + 1) (b + 1)
                (slotExtend (I := I) (M := M) g a b Φ)
                (covGrad (I := I) (M := M) g p a W))).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j *
            ((Module.finrank ℝ E : ℝ) *
              ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
        refine le_trans (ih p (a + 1) (b + 1) (slotExtend (I := I) (M := M) g a b Φ)
          (covGrad (I := I) (M := M) g p a W) x) ?_
        refine mul_le_mul_of_nonneg_left ?_ hGj_nn
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hWinner : (∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g p ((a + 1) + l) x
                ((iteratedCovGrad (I := I) g p (a + 1) l
                  (covGrad (I := I) (M := M) g p a W)).toSection x)) =
            ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hcW_def]
          dsimp only
          rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g p a l W x]
        rw [hWinner]
        have hΦle : riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
              ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                (slotExtend (I := I) (M := M) g a b Φ)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) * cΦ i := by
          rw [hcΦ_def]
          dsimp only
          exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g a b Φ i x
        calc riemannianFiberNormSq (I := I) (M := M) g (a + 1) ((b + 1) + i) x
                ((iteratedCovGrad (I := I) g (a + 1) (b + 1) i
                  (slotExtend (I := I) (M := M) g a b Φ)).toSection x) *
              ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
            ≤ ((Module.finrank ℝ E : ℝ) * cΦ i) * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1) :=
                mul_le_mul_of_nonneg_right hΦle
                  (Finset.sum_nonneg (fun l _ => hcW_nn (l + 1)))
          _ = (Module.finrank ℝ E : ℝ) * (cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)) := by
                ring
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left hTermA (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hTermB (by norm_num : (0:ℝ) ≤ 2))) ?_
      set Gj : ℝ := diagonalGridGrowthFactor (E := E) j with hGj_def
      set SA : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), cW l
        with hSA_def
      set SB : ℝ := ∑ i ∈ Finset.range (j + 1), cΦ i * ∑ l ∈ Finset.range (j + 1 - i), cW (l + 1)
        with hSB_def
      set DG : ℝ := ∑ i ∈ Finset.range (j + 1 + 1),
        cΦ i * ∑ l ∈ Finset.range (j + 1 + 1 - i), cW l with hDG_def
      have hstep : SA + (Module.finrank ℝ E : ℝ) * SB ≤ ((Module.finrank ℝ E : ℝ) + 1) * DG := by
        rw [hSA_def, hSB_def, hDG_def]
        exact diagonalGrid_step_le (Module.finrank ℝ E : ℝ) hn_nn j cΦ cW hcΦ_nn hcW_nn
      have hGdiag_succ : diagonalGridGrowthFactor (E := E) (j + 1) =
          (2 * ((Module.finrank ℝ E : ℝ) + 1)) * Gj := by
        rw [hGj_def, diagonalGridGrowthFactor, diagonalGridGrowthFactor, pow_succ]; ring
      rw [hGdiag_succ]
      have hGj_nn' : (0 : ℝ) ≤ Gj := hGj_nn
      nlinarith only [mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 2 * Gj), hGj_nn',
        hstep]

end Spectral
end Analysis
end DifferentialGeometry

end
