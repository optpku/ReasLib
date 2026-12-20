/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.Multiplier
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M]

omit [Module.Finite ℝ E] [T2Space M] in
private lemma exists_phiSupBound
    (_g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, |((φ : M → ℝ) x)| ≤ C := by
  classical
  have hcont : Continuous (fun x : M => |((φ : M → ℝ) x)|) :=
    continuous_abs.comp φ.contMDiff.continuous
  have hCpt := (isCompact_univ (X := M)).image hcont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  have hxC : |((φ : M → ℝ) x)| ≤ C₀ := hC₀ ⟨x, Set.mem_univ _, rfl⟩
  exact hxC.trans (le_max_left _ _)

noncomputable def phiSupBound
    (_g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) : ℝ :=
  Classical.choose (exists_phiSupBound (I := I) (M := M) _g φ)

omit [Module.Finite ℝ E] [T2Space M] in
lemma phiSupBound_nonneg
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    0 ≤ phiSupBound (I := I) (M := M) g φ :=
  (Classical.choose_spec
    (exists_phiSupBound (I := I) (M := M) g φ)).1

omit [Module.Finite ℝ E] [T2Space M] in
lemma abs_phi_le_phiSupBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (x : M) :
    |((φ : M → ℝ) x)| ≤ phiSupBound (I := I) (M := M) g φ :=
  (Classical.choose_spec
    (exists_phiSupBound (I := I) (M := M) g φ)).2 x

lemma memLp_phi_mul_lp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemLp (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact (memLp_top_of_bound φ.contMDiff.continuous.aestronglyMeasurable (phiSupBound g φ)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_phi_le_phiSupBound g φ x)).smul (Lp.memLp f)

private theorem ae_phi_norm_le (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, ‖φ x‖ ≤ phiSupBound g φ :=
  Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_phi_le_phiSupBound g φ x

noncomputable def smoothMulLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  Lp.smulOfBound φ.contMDiff.continuous.aestronglyMeasurable (ae_phi_norm_le g φ)

noncomputable def smoothMulLpFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothMulLp g φ f

lemma smoothMulLpFun_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (smoothMulLpFun (I := I) (M := M) g φ f :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) :=
  Lp.coeFn_smulOfBound φ.contMDiff.continuous.aestronglyMeasurable (ae_phi_norm_le g φ) f

theorem smoothMulLpFun_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f₁ f₂ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpFun (I := I) (M := M) g φ (f₁ + f₂) =
      smoothMulLpFun (I := I) (M := M) g φ f₁ +
        smoothMulLpFun (I := I) (M := M) g φ f₂ := by
  exact map_add (smoothMulLp g φ) f₁ f₂

theorem smoothMulLpFun_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpFun (I := I) (M := M) g φ (c • f) =
      c • smoothMulLpFun (I := I) (M := M) g φ f := by
  exact map_smul (smoothMulLp g φ) c f

noncomputable def smoothMulLpLin
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (smoothMulLp g φ).toLinearMap

@[simp] lemma smoothMulLpLin_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLpLin (I := I) (M := M) g φ f =
      smoothMulLpFun (I := I) (M := M) g φ f := rfl

theorem norm_smoothMulLpFun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖smoothMulLpFun (I := I) (M := M) g φ f‖ ≤
      phiSupBound (I := I) (M := M) g φ * ‖f‖ := by
  refine ((smoothMulLp g φ).le_opNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Lp.norm_smulOfBound_le φ.contMDiff.continuous.aestronglyMeasurable
    (ae_phi_norm_le g φ) (phiSupBound_nonneg g φ)

theorem smoothMulLpFun_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x : M, |((φ : M → ℝ) x)| ≤ C) ∧
      ∀ (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)),
        ‖smoothMulLpFun (I := I) (M := M) g φ f‖ ≤ C * ‖f‖ :=
  ⟨phiSupBound (I := I) (M := M) g φ,
    phiSupBound_nonneg (I := I) (M := M) g φ,
    abs_phi_le_phiSupBound (I := I) (M := M) g φ,
    norm_smoothMulLpFun_le (I := I) (M := M) g φ⟩

@[simp] lemma smoothMulLp_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    smoothMulLp (I := I) (M := M) g φ f =
      smoothMulLpFun (I := I) (M := M) g φ f := rfl

theorem smoothMulLp_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x : M, |((φ : M → ℝ) x)| ≤ C) ∧
      ‖smoothMulLp (I := I) (M := M) g φ‖ ≤ C := by
  refine ⟨phiSupBound (I := I) (M := M) g φ,
    phiSupBound_nonneg (I := I) (M := M) g φ,
    abs_phi_le_phiSupBound (I := I) (M := M) g φ, ?_⟩
  exact Lp.norm_smulOfBound_le φ.contMDiff.continuous.aestronglyMeasurable
    (ae_phi_norm_le g φ) (phiSupBound_nonneg g φ)

theorem smoothMulLp_apply_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (smoothMulLp (I := I) (M := M) g φ f :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (φ : M → ℝ) x * (f : M → ℝ) x) := by
  rw [smoothMulLp_apply]
  exact smoothMulLpFun_coeFn (I := I) (M := M) g φ f

theorem smoothMulLp_injective
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g), φ x ≠ 0) :
    Function.Injective (smoothMulLp (I := I) (M := M) g φ) := by
  intro u v huv
  apply Lp.ext
  filter_upwards [hφ, smoothMulLp_apply_coeFn g φ u, smoothMulLp_apply_coeFn g φ v]
    with x hx hux hvx
  have heq := congrArg
    (fun f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => f x) huv
  rw [hux, hvx] at heq
  exact mul_left_cancel₀ hx heq

theorem norm_smoothMulLp_le_of_bound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ x : M, |φ x| ≤ C) :
    ‖smoothMulLp (I := I) (M := M) g φ‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [smoothMulLp_apply_coeFn (I := I) (M := M) g φ f] with x hx
  rw [hx, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)

private theorem dist_smoothMulLp_le_continuousMap_dist
    (g : SmoothRiemannianMetric I M) (φ ψ : C^∞⟮I, M; ℝ⟯) :
    dist (smoothMulLp (I := I) (M := M) g φ)
        (smoothMulLp (I := I) (M := M) g ψ) ≤
      dist (⟨φ, φ.contMDiff.continuous⟩ : C(M, ℝ))
        (⟨ψ, ψ.contMDiff.continuous⟩ : C(M, ℝ)) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hsub := Lp.coeFn_sub
    (smoothMulLp (I := I) (M := M) g φ f)
    (smoothMulLp (I := I) (M := M) g ψ f)
  have hφ := smoothMulLp_apply_coeFn (I := I) (M := M) g φ f
  have hψ := smoothMulLp_apply_coeFn (I := I) (M := M) g ψ f
  filter_upwards [hsub, hφ, hψ] with x hsubx hφx hψx
  rw [hsubx, Pi.sub_apply, hφx, hψx]
  calc
    ‖φ x * f x - ψ x * f x‖ = ‖φ x - ψ x‖ * ‖f x‖ := by
      rw [← sub_mul, norm_mul]
    _ ≤ ‖(⟨φ, φ.contMDiff.continuous⟩ : C(M, ℝ)) -
          (⟨ψ, ψ.contMDiff.continuous⟩ : C(M, ℝ))‖ * ‖f x‖ := by
      gcongr
      exact ContinuousMap.norm_coe_le_norm
        ((⟨φ, φ.contMDiff.continuous⟩ : C(M, ℝ)) -
          (⟨ψ, ψ.contMDiff.continuous⟩ : C(M, ℝ))) x

theorem continuousOn_smoothMulLp_apply
    (g : SmoothRiemannianMetric I M) {K : Set ℝ}
    (φ : ℝ → C^∞⟮I, M; ℝ⟯)
    (hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2)
      (K ×ˢ (Set.univ : Set M)))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContinuousOn f K) :
    ContinuousOn (fun t => smoothMulLp (I := I) (M := M) g (φ t) (f t)) K := by
  let Φ : ℝ → C(M, ℝ) := fun t => ⟨φ t, (φ t).contMDiff.continuous⟩
  have hΦ : ContinuousOn Φ K := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    change ContinuousOn (fun p : ℝ × M => φ p.1 p.2)
      (K ×ˢ (Set.univ : Set M))
    exact hφ
  have hmul : ContinuousOn
      (fun t => smoothMulLp (I := I) (M := M) g (φ t)) K := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousOn_iff.mp hΦ) t ht ε hε
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    exact (dist_smoothMulLp_le_continuousMap_dist
      (I := I) (M := M) g (φ s) (φ t)).trans_lt (hclose s hs hst)
  exact hmul.clm_apply hf

theorem smoothMulLp_mul
    (g : SmoothRiemannianMetric I M) (φ ψ : C^∞⟮I, M; ℝ⟯) :
    (smoothMulLp (I := I) (M := M) g φ).comp
        (smoothMulLp (I := I) (M := M) g ψ) =
      smoothMulLp (I := I) (M := M) g (φ * ψ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hφ := smoothMulLp_apply_coeFn (I := I) (M := M) g φ
    (smoothMulLp (I := I) (M := M) g ψ f)
  have hψ := smoothMulLp_apply_coeFn (I := I) (M := M) g ψ f
  have hmul := smoothMulLp_apply_coeFn (I := I) (M := M) g (φ * ψ) f
  filter_upwards [hφ, hψ, hmul] with x hφx hψx hmulx
  rw [ContinuousLinearMap.comp_apply, hφx, hψx, hmulx]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
  ring

@[simp] theorem smoothMulLp_one
    (g : SmoothRiemannianMetric I M) :
    smoothMulLp (I := I) (M := M) g 1 =
      ContinuousLinearMap.id ℝ
        (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hone := smoothMulLp_apply_coeFn (I := I) (M := M) g 1 f
  filter_upwards [hone] with x honex
  rw [honex, ContinuousLinearMap.id_apply]
  simp only [ContMDiffMap.coe_one, Pi.one_apply, one_mul]

end Laplacian
end Analysis
end DifferentialGeometry

end
