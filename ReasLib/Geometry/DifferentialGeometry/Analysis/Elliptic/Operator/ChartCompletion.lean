/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.SmoothBridge
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.NormEquivalence
import ReasLib.MeasureTheory.Function.LpConvergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Chart
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.HigherOrder

/-! # Chart Sobolev convergence and the H¹ completion -/

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open Analysis.Sobolev.Equivalence

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma eLpNorm_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        eLpNorm f.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    eLpNorm_riemannianVolumeMeasure_le_const_mul_wkpNormChart_uniform
      (I := I) (M := M) g (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨C, hC_nn, ?_⟩
  intro f
  exact hbound f.smooth.continuous.measurable

private lemma eLpNorm_gNormGrad_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        eLpNorm (fun x : M => Real.sqrt
            (g.inner x (gradFun (I := I) g f.toFun x)
              (gradFun (I := I) g f.toFun x))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    Analysis.Sobolev.Equivalence.eLpNorm_g_norm_gradFun_le_const_mul_wkpNormChart_smooth_uniform
      (I := I) (M := M) g (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨C, hC_nn, ?_⟩
  intro f
  exact hbound f.smooth

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_gNormGrad_sq_toReal_eq_integral_inner_grad
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) :
    (eLpNorm (fun x : M => Real.sqrt
          (g.inner x (gradFun (I := I) g f.toFun x)
            (gradFun (I := I) g f.toFun x))) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ^ 2 =
      ∫ x, g.inner x
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let fMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f.toFun, f.smooth⟩
  set ψ : M → ℝ := fun x : M => Real.sqrt
    (g.inner x (gradFun (I := I) g f.toFun x)
      (gradFun (I := I) g f.toFun x)) with hψ_def
  have hψ_sq : ∀ x : M, ψ x ^ 2 =
      g.inner x ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    intro x
    rw [hψ_def]
    rw [sq]
    rw [Real.mul_self_sqrt (SmoothRiemannianMetric_inner_self_nonneg g x _)]
    rw [grad_g_apply]
    congr 1
  have hψ_cont : Continuous ψ := by
    have h_inner_cont : Continuous (fun x : M =>
        g.inner x (gradFun (I := I) g f.toFun x) (gradFun (I := I) g f.toFun x)) := by
      have h1 : (fun x : M =>
          g.inner x (gradFun (I := I) g f.toFun x) (gradFun (I := I) g f.toFun x)) =
          (fun x : M =>
            g.inner x ((gradG (I := I) g fMap :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g fMap :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) := by
        funext x
        rw [grad_g_apply]
        congr 1
      rw [h1]
      exact f.continuous_inner_grad f
    exact h_inner_cont.sqrt
  have hψ_memLp : MemLp ψ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hψ_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hψ_memLp.toLp ψ
  have h_inner := real_inner_self_eq_norm_sq ψ_Lp
  rw [L2.inner_def (𝕜 := ℝ)] at h_inner
  have h_norm_eq : ‖ψ_Lp‖ = (eLpNorm ψ 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal :=
    MeasureTheory.Lp.norm_toLp _ _
  rw [h_norm_eq] at h_inner
  have hae : (fun a : M =>
      @inner ℝ _ _
        ((ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) a)
        ((ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
        (fun a : M => ψ a * ψ a) := by
    have hae_coe : (ψ_Lp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] ψ := MemLp.coeFn_toLp _
    filter_upwards [hae_coe] with a ha
    rw [ha]; rfl
  rw [integral_congr_ae hae] at h_inner
  have h_integrand_eq :
      (fun a : M => ψ a * ψ a) = (fun a : M =>
        g.inner a ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) a)
            ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) a)) := by
    funext a
    rw [← sq]
    exact hψ_sq a
  rw [h_integrand_eq] at h_inner
  exact h_inner.symm

lemma norm_smoothScalar_le_const_mul_wkpNormChart_one
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SmoothScalar g,
        wkpNormChart (I := I) (M := M) 1 2 f.toFun ≠ ⊤ →
          ‖f‖ ≤ C *
            (wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀_bnd⟩ :=
    eLpNorm_smoothScalar_le_const_mul_wkpNormChart_one (I := I) (M := M) g
  obtain ⟨C₁, hC₁_nn, hC₁_bnd⟩ :=
    eLpNorm_gNormGrad_smoothScalar_le_const_mul_wkpNormChart_one (I := I) (M := M) g
  refine ⟨C₀ + C₁, add_nonneg hC₀_nn hC₁_nn, ?_⟩
  intro f h_wkpNorm_ne_top
  have h_sq : ‖f‖ ^ 2 = smoothScalarH1Inner (I := I) (M := M) f f :=
    f.norm_sq_eq_inner_self
  set L : ℝ := (eLpNorm f.toFun 2
    (riemannianVolumeMeasure (I := I) (M := M) g)).toReal with hL_def
  set Gnorm : ℝ := (eLpNorm (fun x : M => Real.sqrt
          (g.inner x (gradFun (I := I) g f.toFun x)
            (gradFun (I := I) g f.toFun x))) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal with hGnorm_def
  have h_L_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have h_Gnorm_nn : 0 ≤ Gnorm := ENNReal.toReal_nonneg
  have h_int_f_sq : ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = L ^ 2 := by
    rw [hL_def]
    simpa only [pow_two] using f.memLp_two.integral_sq_eq_eLpNorm_toReal_sq
  have h_int_g_grad : ∫ x, g.inner x
        ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨f.toFun, f.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = Gnorm ^ 2 := by
    rw [hGnorm_def]
    exact (eLpNorm_gNormGrad_sq_toReal_eq_integral_inner_grad (I := I) (M := M) g f).symm
  have h_norm_sq_eq : ‖f‖ ^ 2 = L ^ 2 + Gnorm ^ 2 := by
    rw [h_sq]
    unfold smoothScalarH1Inner
    rw [h_int_f_sq, h_int_g_grad]
  have h_norm_le_sum : ‖f‖ ≤ L + Gnorm := by
    have hnn : 0 ≤ L + Gnorm := add_nonneg h_L_nn h_Gnorm_nn
    have h_sq_le : ‖f‖ ^ 2 ≤ (L + Gnorm) ^ 2 := by
      rw [h_norm_sq_eq]
      have h_2lg : 0 ≤ 2 * L * Gnorm := by positivity
      nlinarith [h_2lg]
    exact abs_le_of_sq_le_sq' h_sq_le hnn |>.2
  set N : ℝ := (wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal with hN_def
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  have h_L_le_C0N : L ≤ C₀ * N := by
    have h_bd := hC₀_bnd f
    have h_toReal_bd : L ≤ (ENNReal.ofReal C₀ *
        wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
      rw [hL_def]
      apply ENNReal.toReal_mono _ h_bd
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_wkpNorm_ne_top
    have h_eq :
        (ENNReal.ofReal C₀ *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal =
          C₀ * N := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nn, hN_def]
    rw [← h_eq]
    exact h_toReal_bd
  have h_Gnorm_le_C1N : Gnorm ≤ C₁ * N := by
    have h_bd := hC₁_bnd f
    have h_toReal_bd : Gnorm ≤ (ENNReal.ofReal C₁ *
        wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal := by
      rw [hGnorm_def]
      apply ENNReal.toReal_mono _ h_bd
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_wkpNorm_ne_top
    have h_eq :
        (ENNReal.ofReal C₁ *
            wkpNormChart (I := I) (M := M) 1 2 f.toFun).toReal =
          C₁ * N := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_nn, hN_def]
    rw [← h_eq]
    exact h_toReal_bd
  calc ‖f‖ ≤ L + Gnorm := h_norm_le_sum
    _ ≤ C₀ * N + C₁ * N := add_le_add h_L_le_C0N h_Gnorm_le_C1N
    _ = (C₀ + C₁) * N := by ring


/-- Approximation in the chart seminorm, with the error tending to zero. -/
theorem exists_smoothScalar_tendsto_chart (g : SmoothRiemannianMetric I M)
    {k : ℕ} {u : M → ℝ} (hu : MemWkpChart (I := I) k 2 u) :
    ∃ v : ℕ → SmoothScalar g, Tendsto
      (fun i => wkpNormChart (I := I) k 2 (u - (v i).toFun)) atTop (𝓝 0) := by
  choose f hf h using fun n : ℕ => contMDiff_dense_in_WkpChart
    (p := 2) (by norm_num) (by norm_num) hu
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  refine ⟨fun n => ⟨f n, hf n⟩, ?_⟩
  have ht := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) h

/-- A smooth sequence converging in a positive chart order has an H¹ limit
whose L² class is the given one. This supplies the lift even for an arbitrary
L² class with weak first derivatives. -/
theorem exists_H1Compl_of_tendsto_chart (g : SmoothRiemannianMetric I M)
    {k : ℕ} {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemWkpChart (I := I) (k + 1) 2 (u : M → ℝ))
    {v : ℕ → SmoothScalar g}
    (ht : Tendsto (fun i => wkpNormChart (I := I) (k + 1) 2 ((u : M → ℝ) - (v i).toFun))
      atTop (𝓝 0)) :
    ∃ w : H1Compl g, H1ComplToLp g w = u ∧
      Tendsto (fun i => smoothToH1Compl g (v i)) atTop (𝓝 w) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hv (i : ℕ) : MemWkpChart (I := I) (k + 1) 2 (v i).toFun :=
    memWkpChart_of_contMDiff_k hp _ (v i).smooth
  have hpair := tendsto_wkpNormChart_sub_prod hp hu hv ht (Nat.succ_pos k)
  have hc : CauchySeq v := by
    obtain ⟨C, hC, h⟩ := norm_smoothScalar_le_const_mul_wkpNormChart_one g
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hpair).const_mul C
    rw [ENNReal.toReal_zero, mul_zero] at hlim
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max N.1 N.2, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (h (v a - v b)
      (wkpNormChart_lt_top_of_memWkpChart hp
        (memWkpChart_of_contMDiff_k hp _ (v a - v b).smooth)).ne)
      (hN (a, b) ⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans hb⟩)
  have hc' : CauchySeq (fun i => smoothToH1Compl g (v i)) :=
    hc.map (smoothToH1Compl g).uniformContinuous
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨w, ?_, hw⟩
  have hl : TendstoInLp 2 (riemannianVolumeMeasure I M g) (fun i => (v i).toFun) u := by
    obtain ⟨C, _, h⟩ := eLpNorm_riemannianVolumeMeasure_le_const_mul_wkpNormChart_uniform
      g hp (by norm_num)
    have hlim := ENNReal.Tendsto.const_mul ht (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine TendstoInLp.of_tendsto_eLpNorm (fun i => (v i).memLp_two) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun i => ?_
    rw [eLpNorm_sub_comm]
    exact (h ((Lp.stronglyMeasurable u).measurable.sub (v i).smooth.continuous.measurable)).trans
      (mul_le_mul_right (wkpNormChart_mono_order (I := I) (Nat.succ_pos k) 2 _) _)
  have ht' : Tendsto (fun i => smoothToLp g (v i)) atTop (𝓝 u) := by
    have := hl.tendsto_toLp
    rw [Lp.toLp_coeFn] at this
    exact this
  refine tendsto_nhds_unique ?_ ht'
  exact (((H1ComplToLp g).continuous.tendsto w).comp hw).congr'
    (Eventually.of_forall fun i => H1ComplToLp_smoothToH1Compl g (v i))

/-- Identification in the completion uses the injectivity of its L² realization. -/
theorem tendsto_H1Compl_of_tendsto_chart (g : SmoothRiemannianMetric I M)
    {k : ℕ} {u : H1Compl g}
    (hu : MemWkpChart (I := I) (k + 1) 2 (H1ComplToLp g u : M → ℝ))
    {v : ℕ → SmoothScalar g}
    (ht : Tendsto (fun i => wkpNormChart (I := I) (k + 1) 2
      ((H1ComplToLp g u : M → ℝ) - (v i).toFun)) atTop (𝓝 0)) :
    Tendsto (fun i => smoothToH1Compl g (v i)) atTop (𝓝 u) := by
  obtain ⟨w, he, hw⟩ := exists_H1Compl_of_tendsto_chart g (v := v) hu ht
  rwa [H1ComplToLp_injective g he] at hw

open DifferentialGeometry.Analysis.Sobolev.Euclidean

/-- Extend an estimate on smooth functions to the chart Sobolev domain.
The target can have a different dimension, exponent and reference measure.
Continuity into the target Lᵖ space identifies the limit, so there is no
extra assumption on derivatives of the unknown function. -/
theorem chartSobolev_bound_of_smooth (g : SmoothRiemannianMetric I M)
    {d k m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : ae (volume.restrict Ω) ≤ ae μ)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (T : H1Compl g →L[ℝ] Lp ℝ p μ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hs : ∀ v : SmoothScalar g, MemWkp m p (T (smoothToH1Compl g v)) Ω ∧
      iteratedWeakSobolevNorm m p (T (smoothToH1Compl g v)) Ω ≤
        C * wkpNormChart (I := I) (k + 1) 2 v.toFun)
    {u : H1Compl g} (hu : MemWkpChart (I := I) (k + 1) 2 (H1ComplToLp g u : M → ℝ)) :
    MemWkp m p (T u) Ω ∧ iteratedWeakSobolevNorm m p (T u) Ω ≤
      C * wkpNormChart (I := I) (k + 1) 2 (H1ComplToLp g u : M → ℝ) := by
  obtain ⟨v, ht⟩ := exists_smoothScalar_tendsto_chart g hu
  have hp₂ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hv (n : ℕ) : MemWkpChart (I := I) (k + 1) 2 (v n).toFun :=
    memWkpChart_of_contMDiff_k hp₂ _ (v n).smooth
  let F := fun i => T (smoothToH1Compl g (v i))
  have hl : Tendsto F atTop (𝓝 (T u)) :=
    (T.continuous.tendsto u).comp (tendsto_H1Compl_of_tendsto_chart g (v := v) hu ht)
  have hc : Tendsto (fun n : ℕ × ℕ => iteratedWeakSobolevNorm m p
      ((F n.1 : EuclideanSpace ℝ (Fin d) → ℝ) - (F n.2 : EuclideanSpace ℝ (Fin d) → ℝ)) Ω)
      atTop (𝓝 0) := by
    have ht' := ENNReal.Tendsto.const_mul
      (tendsto_wkpNormChart_sub_prod hp₂ hu hv ht le_rfl) (a := C) (Or.inr hC)
    rw [mul_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => zero_le) fun n => ?_
    have he : T (smoothToH1Compl g (v n.1 - v n.2)) = F n.1 - F n.2 := by
      rw [map_sub, map_sub]
    have h := (hs (v n.1 - v n.2)).2
    rw [he, wkpNorm_congr_ae hp.out hΩ ((Lp.coeFn_sub _ _).filter_mono hμ)] at h
    exact h
  obtain ⟨hm, he⟩ := MemWkp.limit_of_cauchy_of_tendstoInMeasure hΩ hp.out
    (fun i => (hs (v i)).1) hc hl.tendstoInLp.tendstoInMeasure hμ
  let w := (H1ComplToLp g u : M → ℝ)
  let A := wkpNormChart (I := I) (k + 1) 2 w
  have hlim := (ENNReal.Tendsto.const_mul
    ((tendsto_const_nhds (x := A)).add ht) (a := C) (Or.inr hC)).add he
  rw [add_zero, add_zero] at hlim
  refine ⟨hm, ge_of_tendsto hlim (Eventually.of_forall fun i => ?_)⟩
  have h₁ := (hs (v i)).1
  have h₂ := wkpNorm_sub_le hp.out hΩ h₁ (h₁.sub hp.out hΩ hm)
  have hd : MemWkpChart (I := I) (k + 1) 2 (w - (v i).toFun) := MemWkpChart_sub hp₂ hu (hv i)
  have h₃ := wkpNormChart_sub_le hp₂ hu hd
  simp only [w, sub_sub_cancel] at h₂ h₃
  exact h₂.trans (add_le_add_left ((hs (v i)).2.trans
    (mul_le_mul_of_nonneg_left h₃ zero_le)) _)

end Laplacian
end Analysis
end DifferentialGeometry

end
