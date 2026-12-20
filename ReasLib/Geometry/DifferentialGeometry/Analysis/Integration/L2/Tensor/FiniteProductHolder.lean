/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Holder.Weighted
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Integrability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.MeanInequalities

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section

open Manifold MeasureTheory Set Filter Bundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Integral
section ScalarHolder

variable {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}

theorem lyapunov_pow_le (F : α → ℝ) (hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x)
    {a b c lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hc : c = lam * a + (1 - lam) * b)
    (hFa : MeasureTheory.Integrable (fun x => F x ^ a) μ)
    (hFb : MeasureTheory.Integrable (fun x => F x ^ b) μ) :
    ∫ x, F x ^ c ∂μ ≤
      (∫ x, F x ^ a ∂μ) ^ lam * (∫ x, F x ^ b ∂μ) ^ (1 - lam) := by
  rw [hc]
  exact integral_rpow_le_interpolation ha hb hFa hFb hF_nn hlam0 hlam1

end ScalarHolder

namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_le
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m)) (θ : ι → ℝ)
    (hθ : ∀ m ∈ t, 0 < θ m) (hθ1 : ∑ m ∈ t, θ m = 1) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      ∏ m ∈ t,
        (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
            ^ (1 / θ m)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ θ m := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact MeasureTheory.Holder.integral_prod_le t
    (fun i x => riemannianFiberNormSq g (r i) (s i) x ((S i).toSection x)) θ
    (fun i _ => (S i).continuous_riemannianFiberNormSq)
    (fun i _ x => riemannianFiberNormSq_nonneg g _ _ x _) hθ hθ1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound
    (g : SmoothRiemannianMetric I M) {ι : Type*} [DecidableEq ι]
    (t t₀ : Finset ι) (ht₀ : t₀ ⊆ t)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m))
    (Λ : ι → ℝ) (hΛ_nn : ∀ m ∈ t₀, 0 ≤ Λ m)
    (hΛ : ∀ m ∈ t₀, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m)
    (θ : ι → ℝ) (hθ : ∀ m ∈ t \ t₀, 0 < θ m) (hθ1 : ∑ m ∈ t \ t₀, θ m = 1) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      (∏ m ∈ t₀, Λ m) *
        ∏ m ∈ t \ t₀,
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ (1 / θ m)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ θ m := by
  classical
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hcont : ∀ m : ι, Continuous (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) := by
    intro m
    have hc := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M) (S m)
    refine hc.congr fun x => ?_
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g (r m) (s m) x
        ((S m).toSection x),
      ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M) (S m) x]
  have hnn : ∀ (m : ι) (x : M), 0 ≤
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) :=
    fun m x => riemannianFiberNormSq_nonneg (I := I) (M := M) g (r m) (s m) x _
  have hmaj_cont : Continuous (fun x : M => (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) :=
    continuous_const.mul (continuous_finsetProd _ fun m _ => hcont m)
  have hmaj_int : MeasureTheory.Integrable (fun x : M => (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) μ :=
    (hmaj_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (p := 1)).integrable le_rfl
  have hptw : ∀ x : M, (∏ m ∈ t,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)) ≤
      (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) := by
    intro x
    rw [← Finset.prod_sdiff ht₀ (f := fun m =>
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)),
      mul_comm (∏ m ∈ t₀, Λ m)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun m _ => hnn m x)
    exact Finset.prod_le_prod₀ (fun m _ => hnn m x) fun m hm => hΛ m hm x
  have h1 : (∫ x, ∏ m ∈ t,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ∂μ) ≤
      ∫ x, (∏ m ∈ t₀, Λ m) * ∏ m ∈ t \ t₀,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ∂μ :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun m _ => hnn m x)
      hmaj_int (Filter.Eventually.of_forall hptw)
  refine h1.trans ?_
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (holder_integral_prod_riemannianFiberNormSq_le (I := I) (M := M) g (t \ t₀) r s S θ hθ hθ1)
    (Finset.prod_nonneg hΛ_nn)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (r s : ι → ℕ) (S : ∀ m, SmoothCcTensor g (r m) (s m))
    (e : ι → ℕ) (k : ℕ) (hk : 0 < k) (he : ∑ m ∈ t, e m = k)
    (Λ : ι → ℝ) (hΛ_nn : ∀ m ∈ t, e m = 0 → 0 ≤ Λ m)
    (hΛ : ∀ m ∈ t, e m = 0 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m) :
    (∫ x, ∏ m ∈ t,
        riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      (∏ m ∈ t.filter (fun m => e m = 0), Λ m) *
        ∏ m ∈ t.filter (fun m => 0 < e m),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x)
              ^ ((k : ℝ) / (e m : ℝ))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ ((e m : ℝ) / (k : ℝ)) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set t₀ : Finset ι := t.filter (fun m => e m = 0) with ht₀_def
  have ht₀ : t₀ ⊆ t := Finset.filter_subset _ t
  have hsdiff : t \ t₀ = t.filter (fun m => 0 < e m) := by
    rw [ht₀_def, ← Finset.filter_not]
    exact Finset.filter_congr fun m _ => by simp [Nat.pos_iff_ne_zero]
  have hθ : ∀ m ∈ t \ t₀, 0 < (e m : ℝ) / (k : ℝ) := by
    intro m hm
    rw [hsdiff, Finset.mem_filter] at hm
    exact div_pos (Nat.cast_pos.mpr hm.2) hkR
  have hθ1 : ∑ m ∈ t \ t₀, (e m : ℝ) / (k : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hsum : ∑ m ∈ t \ t₀, (e m : ℝ) = ∑ m ∈ t, (e m : ℝ) := by
      refine Finset.sum_subset (Finset.sdiff_subset) fun m hm hnot => ?_
      have : m ∈ t₀ := by
        by_contra h0
        exact hnot (Finset.mem_sdiff.mpr ⟨hm, h0⟩)
      rw [ht₀_def, Finset.mem_filter] at this
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) this.2
    rw [hsum, ← Nat.cast_sum, he, div_self hkR.ne']
  have hΛ_nn' : ∀ m ∈ t₀, 0 ≤ Λ m := by
    intro m hm
    rw [ht₀_def, Finset.mem_filter] at hm
    exact hΛ_nn m hm.1 hm.2
  have hΛ' : ∀ m ∈ t₀, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r m) (s m) x ((S m).toSection x) ≤ Λ m := by
    intro m hm
    rw [ht₀_def, Finset.mem_filter] at hm
    exact hΛ m hm.1 hm.2
  have hmain := holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound (I := I) (M := M)
    g t t₀ ht₀ r s S Λ hΛ_nn' hΛ' (fun m => (e m : ℝ) / (k : ℝ)) hθ hθ1
  refine hmain.trans (le_of_eq ?_)
  rw [hsdiff]
  refine congrArg _ (Finset.prod_congr rfl fun m hm => ?_)
  rw [one_div_div]

end Connection

namespace L2

alias holder_integral_prod_riemannianFiberNormSq_le :=
  Connection.holder_integral_prod_riemannianFiberNormSq_le
alias holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound :=
  Connection.holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound
alias holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound :=
  Connection.holder_integral_prod_riemannianFiberNormSq_natWeight_le_of_sup_bound

end L2
end Integral
end DifferentialGeometry

end
