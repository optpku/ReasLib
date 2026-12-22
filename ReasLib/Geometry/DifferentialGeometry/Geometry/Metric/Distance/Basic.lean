/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

noncomputable def riemannianEDistOf
    (g : SmoothRiemannianMetric I M) (x y : M) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist I x y

theorem riemannianEDistOf_self
    (g : SmoothRiemannianMetric I M) (x : M) :
    riemannianEDistOf (I := I) g x x = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x x = 0
  exact Manifold.riemannianEDist_self

theorem edistOf_iInf
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y =
      ⨅ (γ : Path x y) (_ : CMDiff 1 γ),
        ∫⁻ t, ENNReal.ofReal (Real.sqrt
          (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x y = _
  rw [Manifold.riemannianEDist]
  refine iInf_congr fun γ => ?_
  refine iInf_congr fun hγ => ?_
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

theorem riemannianEDistOf_comm
    (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y = riemannianEDistOf (I := I) g y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

theorem riemannianEDistOf_triangle
    (g : SmoothRiemannianMetric I M) (x y z : M) :
    riemannianEDistOf (I := I) g x z ≤
      riemannianEDistOf (I := I) g x y + riemannianEDistOf (I := I) g y z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

theorem riemannianEDistOf_toReal_triangle
    (g : SmoothRiemannianMetric I M) (x y z : M)
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    (riemannianEDistOf g x z).toReal ≤
      (riemannianEDistOf g x y).toReal + (riemannianEDistOf g y z).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (riemannianEDistOf_triangle g x y z)
  rwa [ENNReal.toReal_add hxy hyz] at hreal

def metricPathELength (g : SmoothRiemannianMetric I M)
    (γ : Real → M) (a b : Real) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

theorem metricPathELength_eq (g : SmoothRiemannianMetric I M)
    (γ : Real → M) (a b : Real) :
    metricPathELength (I := I) g γ a b =
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength I γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

theorem metricPathELength_congr (g g' : SmoothRiemannianMetric I M)
    {γ : Real → M} {a b : Real}
    (h : ∀ t ∈ Set.Ioo a b, g'.inner (γ t) = g.inner (γ t)) :
    metricPathELength (I := I) g' γ a b = metricPathELength (I := I) g γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [h t ht]

theorem metricPathELength_mono (g : SmoothRiemannianMetric I M)
    (γ : Real → M) {a b a' b' : Real} (ha : a' ≤ a) (hb : b ≤ b') :
    metricPathELength (I := I) g γ a b ≤ metricPathELength (I := I) g γ a' b' := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_mono ha hb

theorem edistOf_le_metricPathELength (g : SmoothRiemannianMetric I M)
    {γ : Real → M} {a b : Real} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b)) :
    riemannianEDistOf (I := I) g (γ a) (γ b) ≤
      metricPathELength (I := I) g γ a b := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I (γ a) (γ b) ≤ Manifold.pathELength I γ a b
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab

theorem exists_lt_of_edistOf_lt (g : SmoothRiemannianMetric I M)
    {x y : M} {r : ℝ≥0∞} (hr : riemannianEDistOf (I := I) g x y < r) :
    ∃ γ : Real → M, γ 0 = x ∧ γ 1 = y ∧
      ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc 0 1) ∧
      metricPathELength (I := I) g γ 0 1 < r := by
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.exists_lt_of_riemannianEDist_lt hr

/-- A lower bound on the intrinsic distance can be checked on arbitrary
C¹ paths on the unit interval, even when there is no connecting path. -/
theorem le_edistOf_iff (g : SmoothRiemannianMetric I M) {x y : M} {r : ℝ≥0∞} :
    r ≤ riemannianEDistOf g x y ↔
    ∀ γ : ℝ → M, γ 0 = x → γ 1 = y → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) →
      r ≤ metricPathELength g γ 0 1 := by
  constructor
  · rintro h γ rfl rfl hγ
    exact h.trans (edistOf_le_metricPathELength g zero_le_one hγ)
  · intro h
    by_contra! hlt
    obtain ⟨γ, hx, hy, hγ, hlen⟩ := exists_lt_of_edistOf_lt g hlt
    exact hlen.not_ge (h γ hx hy hγ)

/-- Compare lengths before taking the infimum over paths. -/
theorem le_mul_edistOf (g : SmoothRiemannianMetric I M) {x y : M} {r K : ℝ≥0∞}
    (hK : K ≠ 0) (hfin : K ≠ ⊤)
    (h : ∀ γ : ℝ → M, γ 0 = x → γ 1 = y → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) →
      r ≤ K * metricPathELength g γ 0 1) :
    r ≤ K * riemannianEDistOf g x y := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hK) (Or.inl hfin), le_edistOf_iff]
  intro γ hx hy hγ
  rw [ENNReal.div_le_iff_le_mul (Or.inl hK) (Or.inl hfin), mul_comm]
  exact h γ hx hy hγ

theorem riemannianEDistOf_le_of_differential_contracting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      g.inner x v v) (x y : M) :
    riemannianEDistOf (I := J) h (f x) (f y) ≤ riemannianEDistOf (I := I) g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) J 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) J 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hd : mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1 =
      mfderiv I J f (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
    change mfderiv (𝓡∂ 1) J (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  change h.inner (f (γ t)) (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1)
    (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1) ≤ _
  rw [hd]
  exact hmetric (γ t) _

end DifferentialGeometry

end
