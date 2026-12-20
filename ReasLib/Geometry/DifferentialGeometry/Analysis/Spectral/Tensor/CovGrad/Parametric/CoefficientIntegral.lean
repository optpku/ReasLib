/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.SmoothFamily
import ReasLib.Analysis.Calculus.ParametricIntervalIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import Mathlib.Analysis.Calculus.ContDiff.Comp
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Interval

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem contMDiffAt_manifold_param {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : M × ℝ → F) (a b : ℝ) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc a b ⊆ S) (V : Set M) (hV : IsOpen V) (x₀ : M) (hx₀ : x₀ ∈ V)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ g (V ×ˢ S)) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => ∫ t in a..b, g (x, t)) x₀ := by
  rw [contMDiffAt_iff_source, I.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  set chart := extChartAt I x₀ with hchart
  set U' : Set E := chart.target ∩ chart.symm ⁻¹' V with hU'def
  have hsymmCont : ContinuousOn chart.symm chart.target := continuousOn_extChartAt_symm x₀
  have hU'open : IsOpen U' := hsymmCont.isOpen_inter_preimage (isOpen_extChartAt_target x₀) hV
  have hy₀mem : chart x₀ ∈ U' := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    simp only [Set.mem_preimage]
    rw [hchart, extChartAt_to_inv]
    exact hx₀
  have hG : ContDiffOn ℝ ∞ (fun p : E × ℝ => g (chart.symm p.1, p.2)) (U' ×ˢ S) := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm chart.target := contMDiffOn_extChartAt_symm x₀
    have hsymmU' : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm U' := hsymm.mono Set.inter_subset_left
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (Prod.fst : E × ℝ → E)
        (U' ×ˢ S) := contDiff_fst.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : E × ℝ → ℝ)
        (U' ×ˢ S) := contDiff_snd.contMDiff.contMDiffOn
    have hφ : ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : E × ℝ => (chart.symm p.1, p.2)) (U' ×ˢ S) :=
      (hsymmU'.comp hfst (fun p hp => hp.1)).prodMk hsnd
    have hφmaps : Set.MapsTo (fun p : E × ℝ => (chart.symm p.1, p.2)) (U' ×ˢ S)
        (V ×ˢ S) := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩; exact ⟨hy.2, ht⟩
    exact (hg.comp hφ hφmaps).contDiffOn
  exact (intervalIntegral.contDiffOn (a := a) (b := b) hG hU'open (hU'open.prod hS)
    (Set.prod_mono_right hSI)).contDiffAt (hU'open.mem_nhds hy₀mem)

def pathIntegralFib (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (x : M) : TensorRSSpace r s I x :=
  TensorRSSpace.ofModel (∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma pathIntegralFib_toModel (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (x : M) :
    TensorRSSpace.toModel (pathIntegralFib (I := I) (M := M) g₀ r s Φ x) =
      ∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)) := by
  rw [pathIntegralFib, TensorRSSpace.toModel_ofModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem contMDiff_pathIntegralFib_of_jointContMDiff
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) x
        (pathIntegralFib (I := I) (M := M) g₀ r s Φ x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section]
  set e := trivializationAt (TensorRSModel r s ℝ E) (fun z : M => TensorRSSpace r s I z) x₀ with
    hedef
  set g : M × ℝ → TensorRSModel r s ℝ E :=
    fun p : M × ℝ => (e ⟨p.1, (Φ p.2).toSection p.1⟩).2 with hgdef
  have hbase : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hbaseOpen : IsOpen e.baseSet := e.open_baseSet
  have hgContMDiffOn : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, TensorRSModel r s ℝ E) ∞ g
      (e.baseSet ×ˢ S) := by
    intro p hp
    have hsource : (TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) p.1 ((Φ p.2).toSection p.1)) ∈ e.source := by
      rw [Trivialization.mem_source]; exact hp.1
    have hjp : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1))
        ((univ : Set M) ×ˢ S) p := hjoint p ⟨mem_univ _, hp.2⟩
    have hjpAt : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1)) p :=
      hjp.contMDiffAt ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hp.2⟩)
    exact ((e.contMDiffAt_iff (f := fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) q.1 ((Φ q.2).toSection q.1))
          (x₀ := p) hsource).1 hjpAt).2.contMDiffWithinAt
  have hintegral : ContMDiffAt I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun x => ∫ t in (0:ℝ)..1, g (x, t)) x₀ :=
    contMDiffAt_manifold_param g 0 1 S hS hSI e.baseSet hbaseOpen x₀ hbase hgContMDiffOn
  refine hintegral.congr_of_eventuallyEq ?_
  filter_upwards [hbaseOpen.mem_nhds hbase] with x hx
  have hgx_cont : ContinuousOn (fun t : ℝ => g (x, t)) S := by
    intro t ht
    have hgAt : ContinuousAt g (x, t) :=
      (hgContMDiffOn (x, t) ⟨hx, ht⟩).continuousWithinAt.continuousAt
        ((hbaseOpen.prod hS).mem_nhds ⟨hx, ht⟩)
    exact (hgAt.comp (by fun_prop : ContinuousAt (fun t : ℝ => (x, t)) t)).continuousWithinAt
  set Lx := e.continuousLinearEquivAt ℝ x hx with hLx
  have hreadoff : ∀ T : TensorRSSpace r s I x, (e ⟨x, T⟩).2 = Lx T := fun T => rfl
  have hgx_eq : (fun t : ℝ => g (x, t)) = (fun t : ℝ => Lx ((Φ t).toSection x)) := by
    funext t
    change (e ⟨x, (Φ t).toSection x⟩).2 = Lx ((Φ t).toSection x)
    rw [hreadoff]
  have hslice_cont : ContinuousOn (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) S := by
    have hLxslice : ContinuousOn (fun t : ℝ => Lx ((Φ t).toSection x)) S := hgx_eq ▸ hgx_cont
    have hfibre : ContinuousOn (fun t : ℝ => ((Φ t).toSection x : TensorRSSpace r s I x)) S := by
      refine (Lx.symm.continuous.comp_continuousOn hLxslice).congr (fun t _ => ?_)
      exact (Lx.symm_apply_apply _).symm
    exact (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).continuous.comp_continuousOn hfibre
  have hIIm : IntervalIntegrable (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x))
      volume 0 1 := (hslice_cont.mono hSI).intervalIntegrable
  change (e ⟨x, pathIntegralFib (I := I) (M := M) g₀ r s Φ x⟩).2 = ∫ t in (0:ℝ)..1, g (x, t)
  rw [hreadoff]
  set K : TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E :=
    (Lx.toContinuousLinearMap).comp
      (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm.toContinuousLinearMap with hK
  rw [pathIntegralFib]
  have hLxofM : Lx (TensorRSSpace.ofModel (I := I) (x := x)
      (∫ t in (0:ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)))
      = K (∫ t in (0:ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)) := rfl
  rw [hLxofM]
  have hRHS : (fun t : ℝ => g (x, t))
      = (fun t : ℝ => K (TensorRSSpace.toModel ((Φ t).toSection x))) := by
    funext t
    change (e ⟨x, (Φ t).toSection x⟩).2 = K (TensorRSSpace.toModel ((Φ t).toSection x))
    rw [hreadoff, hK, ContinuousLinearMap.comp_apply]
    change Lx ((Φ t).toSection x) = Lx _
    rw [show (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm.toContinuousLinearMap
          (TensorRSSpace.toModel ((Φ t).toSection x)) = (Φ t).toSection x from
        (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).symm_apply_apply _]
  rw [hRHS, ContinuousLinearMap.intervalIntegral_comp_comm K hIIm]

def pathIntegralCoeffField (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ) :
    SmoothCcTensor g₀ r s where
  toSection :=
    { toFun := fun x : M => pathIntegralFib (I := I) (M := M) g₀ r s Φ x
      contMDiff_toFun :=
        contMDiff_pathIntegralFib_of_jointContMDiff (I := I) (M := M) g₀ r s Φ S hS hSI hjoint }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma pathIntegralCoeffField_toSection (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    (x : M) :
    (pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x =
      pathIntegralFib (I := I) (M := M) g₀ r s Φ x := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma pathIntegralCoeffField_toModel (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    (x : M) :
    TensorRSSpace.toModel
        ((pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint).toSection x) =
      ∫ t in (0 : ℝ)..1, (TensorRSSpace.toModel ((Φ t).toSection x)) := by
  rw [pathIntegralCoeffField_toSection, pathIntegralFib_toModel]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Averaging commutes with precomposition by any fixed tensor operator. -/
theorem pathIntegralCoeffField_comp_right
    (g : SmoothRiemannianMetric I M) {a b c : ℕ}
    (A : ℝ → SmoothCcTensor g b c) (W : SmoothCcTensor g a b)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g b c S A) :
    ccOperatorFieldComp g a b c (pathIntegralCoeffField g b c A S hS hSI hA) W =
      pathIntegralCoeffField g a c (fun t => ccOperatorFieldComp g a b c (A t) W)
        S hS hSI (JointlySmoothCcTensorFamily.comp g hA (JointlySmoothCcTensorFamily.const g W)) := by
  let B := fun t => ccOperatorFieldComp g a b c (A t) W
  have hB := JointlySmoothCcTensorFamily.comp g hA (JointlySmoothCcTensorFamily.const g W)
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hI :=
    ((jointContMDiff_toModel_continuous_slice g b c A S hA x).mono hSI).intervalIntegrable (μ := volume)
  have hJ :=
    ((jointContMDiff_toModel_continuous_slice g a c B S hB x).mono hSI).intervalIntegrable (μ := volume)
  apply ContinuousLinearMap.ext
  intro v
  apply Tensor0SSpace.toModel_injective
  dsimp only
  rw [operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
    toModel_tensorRS_apply b c x, toModel_tensorRS_apply a c x,
    pathIntegralCoeffField_toModel,
    pathIntegralCoeffField_toModel, ContinuousLinearMap.intervalIntegral_apply hI,
    ContinuousLinearMap.intervalIntegral_apply hJ]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [← toModel_tensorRS_apply, ← toModel_tensorRS_apply, operatorFieldComposition_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Evaluation of the averaged tensor on any tuple is the integral of its
evaluations. Smoothness supplies the interval integrability. -/
theorem pathIntegralCoeffField_unitModel
    (g : SmoothRiemannianMetric I M) {r : ℕ} {A : ℝ → SmoothCcTensor g 0 r}
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g 0 r S A)
    (x : M) (v : Fin r → E) :
    unitModel g r (pathIntegralCoeffField g 0 r A S hS hSI hA) x v =
      ∫ t in (0 : ℝ)..1, unitModel g r (A t) x v := by
  let e := Tensor0SSpace.toModel (unitTensor (I := I) x)
  have hc := jointContMDiff_toModel_continuous_slice g 0 r A S hA x
  have hI := (hc.mono hSI).intervalIntegrable (μ := volume)
  have hJ := (((ContinuousLinearMap.apply ℝ (Tensor0SModel r ℝ E) e).continuous.comp_continuousOn
    hc).mono hSI).intervalIntegrable (μ := volume)
  simp only [unitModel, toModel_tensorRS_apply, pathIntegralCoeffField_toModel,
    ContinuousLinearMap.intervalIntegral_apply hI]
  exact (ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => E) ℝ v) hJ).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem coeffApp_integrable
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (W : SmoothCcTensor g₀ 0 r)
    (S : Set ℝ) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hcont : ∀ x : M, ContinuousOn
      (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) S)
    (x : M) (v : Fin s → TangentSpace I x) :
    IntervalIntegrable
      (fun t : ℝ => unitModel (I := I) (M := M) g₀ s
        (operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v)
      volume 0 1 := by
  set u : Tensor0SSpace r I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)
      (unitTensor (I := I) (M := M) x) with hu
  have hkey : ∀ t : ℝ,
      unitModel (I := I) (M := M) g₀ s
          (operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v =
        ((TensorRSSpace.toModel ((Φ t).toSection x))
          (Tensor0SSpace.toModel u)) v := by
    intro t
    rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
      toModel_tensorRS_apply (I := I) r s x ((Φ t).toSection x) u]
  have hcontApp : ContinuousOn (fun t : ℝ =>
      ((TensorRSSpace.toModel ((Φ t).toSection x))
        (Tensor0SSpace.toModel u)) v) S := by
    have hstep : ContinuousOn (fun t : ℝ =>
        (TensorRSSpace.toModel ((Φ t).toSection x)) (Tensor0SSpace.toModel u)) S :=
      (ContinuousLinearMap.apply ℝ (Tensor0SModel s ℝ E)
        (Tensor0SSpace.toModel u)).continuous.comp_continuousOn (hcont x)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ v).continuous.comp_continuousOn
      hstep
  have hcontFinal : ContinuousOn (fun t : ℝ =>
      unitModel (I := I) (M := M) g₀ s
        (operatorFieldApply (I := I) (M := M) g₀ r s (Φ t) W) x v) S := by
    refine hcontApp.congr (fun t _ => ?_)
    exact (hkey t).symm
  exact (hcontFinal.mono hSI).intervalIntegrable

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_congr
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ₁ Φ₂ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hj₁ : JointlySmoothCcTensorFamily g₀ r s S Φ₁)
    (hj₂ : JointlySmoothCcTensorFamily g₀ r s S Φ₂)
    (hΦ : Set.EqOn Φ₁ Φ₂ (Set.Icc (0 : ℝ) 1)) :
    pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ₁ S hS hSI hj₁ =
      pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ₂ S hS hSI hj₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  simp only [pathIntegralCoeffField_toModel]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [hΦ (by simpa only [Set.uIcc_of_le zero_le_one] using ht)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_add
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    {Φ Ψ : ℝ → SmoothCcTensor g r s}
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hΦ : JointlySmoothCcTensorFamily g r s S Φ)
    (hΨ : JointlySmoothCcTensorFamily g r s S Ψ) :
    pathIntegralCoeffField g r s Φ S hS hSI hΦ +
      pathIntegralCoeffField g r s Ψ S hS hSI hΨ =
    pathIntegralCoeffField g r s (fun t => Φ t + Ψ t) S hS hSI
      (JointlySmoothCcTensorFamily.add g hΦ hΨ) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  have hIΦ := ((jointContMDiff_toModel_continuous_slice g r s Φ S hΦ x).mono hSI).intervalIntegrable
    (μ := volume)
  have hIΨ := ((jointContMDiff_toModel_continuous_slice g r s Ψ S hΨ x).mono hSI).intervalIntegrable
    (μ := volume)
  simp only [pathIntegralCoeffField_toModel, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply, TensorRSSpace.toModel_add]
  rw [intervalIntegral.integral_add hIΦ hIΨ]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- An identity between operators applied to fixed tensors passes to their
averages. The three input ranks can differ, as in a differential operator
evaluated on a section and its covariant derivatives. -/
theorem pathIntegralCoeffField_apply_eq_add
    (g : SmoothRiemannianMetric I M) {r a b c : ℕ}
    {A : ℝ → SmoothCcTensor g a r} {B : ℝ → SmoothCcTensor g b r}
    {C : ℝ → SmoothCcTensor g c r}
    (U : SmoothCcTensor g 0 a) (V : SmoothCcTensor g 0 b) (W : SmoothCcTensor g 0 c)
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g a r S A)
    (hB : JointlySmoothCcTensorFamily g b r S B)
    (hC : JointlySmoothCcTensorFamily g c r S C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, operatorFieldApply g a r (A t) U =
      operatorFieldApply g b r (B t) V + operatorFieldApply g c r (C t) W) :
    operatorFieldApply g a r (pathIntegralCoeffField g a r A S hS hSI hA) U =
      operatorFieldApply g b r (pathIntegralCoeffField g b r B S hS hSI hB) V +
      operatorFieldApply g c r (pathIntegralCoeffField g c r C S hS hSI hC) W := by
  simp only [← operatorFieldComposition_zero_eq_operatorFieldApply,
    pathIntegralCoeffField_comp_right, pathIntegralCoeffField_add]
  apply pathIntegralCoeffField_congr
  intro t ht
  simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using h t ht

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_sub
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    {Φ Ψ : ℝ → SmoothCcTensor g r s}
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hΦ : JointlySmoothCcTensorFamily g r s S Φ)
    (hΨ : JointlySmoothCcTensorFamily g r s S Ψ) :
    pathIntegralCoeffField g r s Φ S hS hSI hΦ -
      pathIntegralCoeffField g r s Ψ S hS hSI hΨ =
    pathIntegralCoeffField g r s (fun t => Φ t - Ψ t) S hS hSI
      (JointlySmoothCcTensorFamily.sub g hΦ hΨ) := by
  rw [sub_eq_iff_eq_add, pathIntegralCoeffField_add]
  apply pathIntegralCoeffField_congr
  intro t _
  exact (sub_add_cancel _ _).symm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem pathIntegralCoeffField_const
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : SmoothCcTensor g r s)
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S) :
    pathIntegralCoeffField g r s (fun _ => C) S hS hSI
      (JointlySmoothCcTensorFamily.const g C) = C := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply TensorRSSpace.toModel_injective
  simp only [pathIntegralCoeffField_toModel, intervalIntegral.integral_const]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
/-- Averaging over the unit interval commutes with translating every tensor by a
fixed section. -/
theorem pathIntegralCoeffField_translate
    (g : SmoothRiemannianMetric I M) {b c : ℕ}
    (A : ℝ → SmoothCcTensor g b c) (C : SmoothCcTensor g b c)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g b c S A) :
    pathIntegralCoeffField g b c A S hS hSI hA + C =
      pathIntegralCoeffField g b c (fun t => A t + C) S hS hSI
        (JointlySmoothCcTensorFamily.add g hA (JointlySmoothCcTensorFamily.const g C)) := by
  have h := pathIntegralCoeffField_add g hS hSI hA (JointlySmoothCcTensorFamily.const g C)
  rwa [pathIntegralCoeffField_const] at h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
/-- The affine second-order kernel and the pure leading symbol can be averaged
together, with the background tensor subtracted only once. -/
theorem pathIntegralCoeffField_add_sub
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    {Φ Ψ : ℝ → SmoothCcTensor g r s}
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hΦ : JointlySmoothCcTensorFamily g r s S Φ)
    (hΨ : JointlySmoothCcTensorFamily g r s S Ψ) (C : SmoothCcTensor g r s) :
    pathIntegralCoeffField g r s Φ S hS hSI hΦ +
      pathIntegralCoeffField g r s Ψ S hS hSI hΨ - C =
    pathIntegralCoeffField g r s (fun t => Φ t + Ψ t - C) S hS hSI
      (JointlySmoothCcTensorFamily.sub g (A := fun t => Φ t + Ψ t) (B := fun _ => C)
        (JointlySmoothCcTensorFamily.add g hΦ hΨ)
        (JointlySmoothCcTensorFamily.const g C)) := by
  rw [pathIntegralCoeffField_add]
  have h := pathIntegralCoeffField_sub g (Φ := fun t => Φ t + Ψ t) (Ψ := fun _ => C) hS hSI
    (JointlySmoothCcTensorFamily.add g hΦ hΨ)
    (JointlySmoothCcTensorFamily.const g C)
  rwa [pathIntegralCoeffField_const] at h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Integrate a pointwise identity against three applied coefficients of
possibly different ranks. Only the open segment is needed for the identity. -/
theorem integral_eq_unitModel_pathIntegralCoeffField_three
    (g : SmoothRiemannianMetric I M) {r a b c : ℕ}
    {A : ℝ → SmoothCcTensor g a r} {B : ℝ → SmoothCcTensor g b r}
    {C : ℝ → SmoothCcTensor g c r}
    (U : SmoothCcTensor g 0 a) (V : SmoothCcTensor g 0 b) (W : SmoothCcTensor g 0 c)
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g a r S A)
    (hB : JointlySmoothCcTensorFamily g b r S B)
    (hC : JointlySmoothCcTensorFamily g c r S C)
    (x : M) (v : Fin r → E) {f : ℝ → ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t = unitModel g r (operatorFieldApply g a r (A t) U +
      operatorFieldApply g b r (B t) V + operatorFieldApply g c r (C t) W) x v) :
    (∫ t in (0 : ℝ)..1, f t) =
      unitModel g r (operatorFieldApply g a r (pathIntegralCoeffField g a r A S hS hSI hA) U +
        operatorFieldApply g b r (pathIntegralCoeffField g b r B S hS hSI hB) V +
        operatorFieldApply g c r (pathIntegralCoeffField g c r C S hS hSI hC) W) x v := by
  simp only [← operatorFieldComposition_zero_eq_operatorFieldApply,
    pathIntegralCoeffField_comp_right, pathIntegralCoeffField_add, pathIntegralCoeffField_unitModel]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using h t ht

end DifferentialGeometry.Integral.L2

end
