/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Semigroup.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Basic
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

private lemma one_add_pow_mul_resolvent_pow_cancel
    (r lam x : ℝ) (k : ℕ) (h : r * (1 + lam) = 1) :
    (1 + lam) ^ k * x * r ^ k = x := by
  rw [mul_right_comm, ← mul_pow, mul_comm (1 + lam), h, one_pow, one_mul]

private theorem map_eq_of_hilbertBasis_diagonal
    {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X) (d : ι → ℝ) (u v : X)
    (hbasis : ∀ i, T (b i) = d i • b i)
    (hcoeff : ∀ i, (b.repr v) i * d i = (b.repr u) i) :
    T v = u := by
  have hmap : HasSum (fun i => (b.repr v) i • T (b i)) (T v) := by
    simpa only [map_smul] using (b.hasSum_repr v).mapL T
  simp_rw [hbasis, smul_smul, hcoeff] at hmap
  exact hmap.unique (b.hasSum_repr u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem resolventEigenvalue_mul_one_add_laplacianEigenvalue
    (g : SmoothRiemannianMetric I M) (i : EigenIdx g) :
    i.1.val * (1 + EigenIdx.lambda (I := I) (M := M) i) = 1 := by
  unfold EigenIdx.lambda laplacianEigenvalueOf
  have h_pos : 0 < i.1.val := nonzeroResolventEigenvalue_pos i.1
  have h_ne : i.1.val ≠ 0 := h_pos.ne'
  field_simp
  linarith

theorem resolventL2_pow_apply_basis
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (i : EigenIdx g) :
    (resolventL2 g ^ k)
        (resolventHilbertEigenbasisSigma g i) =
      (i.1.val ^ k) •
        resolventHilbertEigenbasisSigma g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := resolventL2_apply_resolventHilbertEigenbasisSigma g i
    rw [pow_succ' (resolventL2 g), mul_apply_eq_comp, ih, map_smul, hb, smul_smul, pow_succ]

theorem exists_resolventL2_pow_preimage_of_weighted_coeff_summable
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (k : ℕ)
    (hsum : Summable (fun i : EigenIdx g =>
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
        ⟪resolventHilbertEigenbasisSigma g i, u⟫_ℝ ^ 2)) :
    ∃ v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
      (resolventL2 g ^ k) v = u := by
  classical
  set b := resolventHilbertEigenbasisSigma g
  let c : EigenIdx g → ℝ := fun i =>
    (1 + EigenIdx.lambda (I := I) (M := M) i) ^ k * (b.repr u) i
  have hc_sq : Summable (fun i => (c i) ^ 2) := by
    have heq : (fun i => (c i) ^ 2) = fun i =>
        (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) *
          ⟪b i, u⟫_ℝ ^ 2 := by
      funext i
      simp only [c]
      rw [b.repr_apply_apply]
      rw [mul_pow]
      rw [← pow_mul]
      congr 2
      omega
    rw [heq]
    exact hsum
  have hc_mem : Memℓp c 2 := by
    apply memℓp_gen
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have heq : (fun i => ‖c i‖ ^ (2 : ℝ≥0∞).toReal) =
        fun i => (c i) ^ 2 := by
      funext i
      rw [hpr]
      rw [Real.norm_eq_abs]
      rw [← sq_abs]
      norm_num
    rw [heq]
    exact hc_sq
  let v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    b.repr.symm ⟨c, hc_mem⟩
  have hv_coeff : ∀ i, (b.repr v) i = c i := by
    intro i
    have hv_repr : b.repr v = ⟨c, hc_mem⟩ := LinearIsometryEquiv.apply_symm_apply _ _
    exact congrArg (fun w => w i) hv_repr
  refine ⟨v, map_eq_of_hilbertBasis_diagonal b
    (resolventL2 g ^ k) (fun i => i.1.val ^ k) u v
    (resolventL2_pow_apply_basis (I := I) (M := M) g k) ?_⟩
  intro i
  calc
    (b.repr v) i * i.1.val ^ k = c i * i.1.val ^ k :=
      congrArg (fun z => z * i.1.val ^ k) (hv_coeff i)
    _ = (b.repr u) i := one_add_pow_mul_resolvent_pow_cancel i.1.val
      (EigenIdx.lambda (I := I) (M := M) i) ((b.repr u) i) k
      (resolventEigenvalue_mul_one_add_laplacianEigenvalue (I := I) (M := M) g i)

theorem exists_laplacianDomainPow_succ_lift_of_weighted_coeff_summable
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (k : ℕ)
    (hsum : Summable (fun i : EigenIdx g =>
      (1 + EigenIdx.lambda (I := I) (M := M) i) ^ (2 * (k + 1)) *
        ⟪resolventHilbertEigenbasisSigma g i, u⟫_ℝ ^ 2)) :
    ∃ u_h : H1Compl g,
      u_h ∈ laplacianDomainPow g (k + 1) ∧
        H1ComplToLp g u_h = u := by
  exact (exists_laplacianDomainPow_lift_iff g k u).mpr
    (exists_resolventL2_pow_preimage_of_weighted_coeff_summable g u (k + 1) hsum)

noncomputable def oneMinusLapHeat (g : SmoothRiemannianMetric I M) (k : ℕ)
    (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) • heatPower g j t

lemma oneMinusLapHeat_apply (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    oneMinusLapHeat g k t u =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) • heatPower g j t u := by
  unfold oneMinusLapHeat
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_apply]

private lemma oneMinusLapHeat_apply_basis
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (i : EigenIdx g) :
    oneMinusLapHeat g k t
        (resolventHilbertEigenbasisSigma g i) =
      ((1 + EigenIdx.lambda (I := I) (M := M) i) ^ k *
          Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) •
        resolventHilbertEigenbasisSigma g i := by
  set b := resolventHilbertEigenbasisSigma g
  set lam := EigenIdx.lambda (I := I) (M := M) i with hlam_def
  rw [oneMinusLapHeat_apply]
  have h_term_eq : ∀ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • heatPower g j t (b i) =
      ((k.choose j : ℝ) * lam ^ j * Real.exp (-lam * t)) • b i := by
    intro j _
    have h_basis : heatPower g j t (b i) =
        (lam ^ j * Real.exp (-lam * t)) • b i :=
      b.heatPower_apply_basis (fun i => EigenIdx.lambda_nonneg i) j ht i
    rw [h_basis]
    rw [smul_smul]
    rw [show (k.choose j : ℝ) * (lam ^ j * Real.exp (-lam * t)) =
      (k.choose j : ℝ) * lam ^ j * Real.exp (-lam * t) from by ring]
  rw [Finset.sum_congr rfl h_term_eq]
  rw [← Finset.sum_smul]
  congr 1
  have h_binom : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * lam ^ j * Real.exp (-lam * t) =
      (1 + lam) ^ k * Real.exp (-lam * t) := by
    rw [← Finset.sum_mul]
    congr 1
    have h_pow := add_pow (lam : ℝ) 1 k
    rw [show ((1 : ℝ) + lam) ^ k = (lam + 1) ^ k from by rw [add_comm]]
    rw [h_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, mul_comm]
  rw [h_binom]

private lemma resolventL2_pow_oneMinusLapHeat_basis
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (i : EigenIdx g) :
    (resolventL2 g ^ k)
        (oneMinusLapHeat g k t
          (resolventHilbertEigenbasisSigma g i)) =
      heatSemigroup g t
        (resolventHilbertEigenbasisSigma g i) := by
  set b := resolventHilbertEigenbasisSigma g
  set lam := EigenIdx.lambda (I := I) (M := M) i
  rw [oneMinusLapHeat_apply_basis (I := I) (M := M) g k ht i]
  rw [(resolventL2 g ^ k).map_smul]
  rw [resolventL2_pow_apply_basis (I := I) (M := M) g k i]
  rw [smul_smul]
  have h_inv : i.1.val * (1 + lam) = 1 :=
    resolventEigenvalue_mul_one_add_laplacianEigenvalue (I := I) (M := M) g i
  rw [one_add_pow_mul_resolvent_pow_cancel _ _ _ _ h_inv]
  exact (heatSemigroup_apply_basis g ht.le i).symm

theorem resolventL2_pow_oneMinusLapHeat_apply
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (resolventL2 g ^ k)
        (oneMinusLapHeat g k t u) =
      heatSemigroup g t u := by
  let b := resolventHilbertEigenbasisSigma g
  have h := ((b.hasSum_repr u).mapL (oneMinusLapHeat g k t)).mapL (resolventL2 g ^ k)
  have h' := (b.hasSum_repr u).mapL (heatSemigroup g t)
  simp only [map_smul, b, resolventL2_pow_oneMinusLapHeat_basis g k ht] at h h'
  exact h.unique h'

/-- An explicit H¹ representative of the heat evolution. The resolvent
factorization witnesses all positive powers of the Laplacian domain. -/
noncomputable def heatSemigroupExplicitLift
    (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    H1Compl g :=
  resolvent g
    ((resolventL2 g ^ k)
      (oneMinusLapHeat g (k + 1) t u_0))

theorem heatSemigroupExplicitLift_mem
    (g : SmoothRiemannianMetric I M) (k : ℕ) (t : ℝ)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupExplicitLift g k t u_0 ∈
      laplacianDomainPow g (k + 1) := by
  unfold heatSemigroupExplicitLift
  rw [laplacianDomainPow_succ_mem_iff]
  exact ⟨oneMinusLapHeat g (k + 1) t u_0, rfl⟩

theorem H1ComplToLp_heatSemigroupExplicitLift
    (g : SmoothRiemannianMetric I M) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u_0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    H1ComplToLp g
        (heatSemigroupExplicitLift g k t u_0) =
      heatSemigroup g t u_0 := by
  have h := resolventL2_pow_oneMinusLapHeat_apply g (k + 1) ht u_0
  rw [pow_succ'] at h
  exact h

theorem heatSemigroupExplicitLift_mem_all
    (g : SmoothRiemannianMetric I M) (k m : ℕ) {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupExplicitLift g k t u ∈ laplacianDomainPow g m := by
  have he : heatSemigroupExplicitLift g k t u = heatSemigroupExplicitLift g m t u := by
    apply H1ComplToLp_injective g
    rw [H1ComplToLp_heatSemigroupExplicitLift g k ht,
      H1ComplToLp_heatSemigroupExplicitLift g m ht]
  rw [he]
  exact laplacianDomainPow_antitone g (Nat.le_succ _)
    (heatSemigroupExplicitLift_mem g m t u)

end HeatEquation
end Analysis
end DifferentialGeometry

end
