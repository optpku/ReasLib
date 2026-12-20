/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Basic
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLpIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_two_inv_preimageDiff
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g}
    (hu_dom : u_h ∈ laplacianDomain g) :
    (2 : ℝ) • gradInnerCLM g φ u_h =
      smoothMulLp g φ
          (laplacianDomain.preimage g ⟨u_h, hu_dom⟩) -
        laplacianDomain.preimage g
          ⟨smoothMulH1Compl g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain g φ hu_dom⟩ -
        smoothMulLp g
          (smoothLaplacianBundle g φ)
          (H1ComplToLp g u_h) := by
  rw [laplacianDomain_preimage_smoothMulH1Compl g φ hu_dom, productSource, oneSubLapCommutator_apply]
  abel

noncomputable def preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl g}
    (hu_h : u_h ∈ laplacianDomainPow g 2) :
    H1Compl g :=
  ((laplacianDomainPow_add_two_iff g 0
    (laplacianDomainPow_succ_subset_laplacianDomain g 1 hu_h)).mp hu_h).choose

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma preimageLift_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl g}
    (hu_h : u_h ∈ laplacianDomainPow g 2) :
    preimageLift g hu_h ∈
      laplacianDomain g := by
  rw [← laplacianDomainPow_one]
  exact ((laplacianDomainPow_add_two_iff g 0
    (laplacianDomainPow_succ_subset_laplacianDomain g 1 hu_h)).mp hu_h).choose_spec.1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma H1ComplToLp_preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl g}
    (hu_h : u_h ∈ laplacianDomainPow g 2) :
    H1ComplToLp g
        (preimageLift g hu_h) =
      laplacianDomain.preimage g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          g 1 hu_h⟩ :=
  ((laplacianDomainPow_add_two_iff g 0
    (laplacianDomainPow_succ_subset_laplacianDomain g 1 hu_h)).mp hu_h).choose_spec.2

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl g}
    (hu_h : u_h ∈ laplacianDomainPow g 2) :
    smoothMulH1Compl g φ u_h ∈
      laplacianDomainPow g 2 ↔
    gradInnerCLM g φ u_h ∈
      Set.image (H1ComplToLp g)
        (laplacianDomain g : Set (H1Compl g)) := by
  have hu := laplacianDomainPow_succ_subset_laplacianDomain g 1 hu_h
  have hφ := smoothMulH1Compl_mem_laplacianDomain g φ hu
  let S := (laplacianDomain g).map (H1ComplToLp g).toLinearMap
  have hmul (ψ : C^∞⟮I, M; ℝ⟯) {v : H1Compl g} (hv : v ∈ laplacianDomain g) :
      smoothMulLp g ψ (H1ComplToLp g v) ∈ S :=
    ⟨_, smoothMulH1Compl_mem_laplacianDomain g ψ hv, H1ComplToLp_smoothMulH1Compl g ψ v⟩
  have h₁ := hmul φ (preimageLift_mem_laplacianDomain g hu_h)
  rw [H1ComplToLp_preimageLift] at h₁
  have h₂ := hmul (smoothLaplacianBundle g φ) hu
  rw [laplacianDomainPow_add_two_iff g 0 hφ, laplacianDomainPow_one]
  change laplacianDomain.preimage g ⟨_, hφ⟩ ∈ S ↔ gradInnerCLM g φ u_h ∈ S
  rw [← S.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num) (x := gradInnerCLM g φ u_h),
    gradInnerCLM_eq_two_inv_preimageDiff g φ hu, S.sub_mem_iff_left h₂,
    S.sub_mem_iff_right h₁]

noncomputable def gradInnerSmoothBundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x => g.inner x (gradFun (I := I) g (φ : C^∞⟮I, M; ℝ⟯) x)
    (gradFun (I := I) g v.toFun x)
  smooth := by
    let vSmooth : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v.toFun, v.smooth⟩
    have h := contMDiff_g_inner_of_smooth_sections g
      (gradG (I := I) g φ) (gradG (I := I) g vSmooth)
    refine h.congr ?_
    intro x
    change g.inner x ((gradG (I := I) g φ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g vSmooth :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x)
    rw [grad_g_apply, grad_g_apply]
    rw [show (vSmooth : M → ℝ) = v.toFun from rfl]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerSmoothBundle_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    (gradInnerSmoothBundle g φ v).toFun x =
      g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x) := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_eq_smoothToLp_bundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerSmooth g φ v =
      smoothToLp g
        (gradInnerSmoothBundle g φ v) := by
  apply MeasureTheory.Lp.ext
  refine (gradInnerSmooth_coeFn g φ v).trans ?_
  refine (MemLp.coeFn_toLp (gradInnerSmoothBundle g φ v).memLp_two).symm.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro x; rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM g φ
        (smoothToH1Compl g v) ∈
      Set.image (H1ComplToLp g)
        (laplacianDomain g : Set (H1Compl g)) := by
  classical
  refine ⟨smoothToH1Compl g
    (gradInnerSmoothBundle g φ v), ?_, ?_⟩
  · exact smoothToH1Compl_mem_laplacianDomain
      (I := I) (M := M) (gradInnerSmoothBundle g φ v)
  · rw [H1ComplToLp_smoothToH1Compl]
    rw [gradInnerCLM_smoothToH1Compl]
    rw [gradInnerSmooth_eq_smoothToLp_bundle]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_smoothToH1Compl_mem_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (k : ℕ) :
    smoothMulH1Compl g φ (smoothToH1Compl g v) ∈ laplacianDomainPow g k := by
  rw [smoothMulH1Compl_smoothToH1Compl]
  exact smoothToH1Compl_mem_laplacianDomainPow g k _

end GradInnerLpIdentity
end Laplacian
end Analysis
end DifferentialGeometry

end
