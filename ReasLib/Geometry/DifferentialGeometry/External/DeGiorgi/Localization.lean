/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallScaling
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension.SmoothApproximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.PositivePart
import ReasLib.MeasureTheory.Measure.Haar.Affine

/-!
# Chapter 06: Localization Helpers

This file exposes reusable local restriction and simple transport lemmas for
subsolutions, supersolutions, and solutions on balls. These results are used
throughout the Harnack and Holder arguments.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

namespace EllipticCoeff

/-- Restrict an elliptic coefficient field to a smaller domain by keeping the
same coefficient matrix and constants and shrinking the a.e. coercivity domain.
-/
noncomputable def restrict
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    EllipticCoeff d Ω' where
  a := A.a
  lam := A.lam
  Λ := A.Λ
  measurable_comp := A.measurable_comp
  hlam := A.hlam
  hΛ := A.hΛ
  coercive := ae_restrict_of_ae_restrict_of_subset hsub A.coercive
  coercive_inv := ae_restrict_of_ae_restrict_of_subset hsub A.coercive_inv

@[simp] theorem restrict_a
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).a = A.a := rfl

@[simp] theorem restrict_lam
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).lam = A.lam := rfl

@[simp] theorem restrict_Λ
    {Ω Ω' : Set E} (A : EllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    (A.restrict hsub).Λ = A.Λ := rfl

end EllipticCoeff

namespace NormalizedEllipticCoeff

/-- Restrict a normalized elliptic coefficient field to a smaller domain. -/
  noncomputable def restrict
    {Ω Ω' : Set E} (A : NormalizedEllipticCoeff d Ω) (hsub : Ω' ⊆ Ω) :
    NormalizedEllipticCoeff d Ω' := by
  refine ⟨A.1.restrict hsub, by simp⟩

end NormalizedEllipticCoeff

omit [NeZero d] in
theorem affine_preimage_ball_mul
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ) = Metric.ball (0 : E) ρ := by
  rw [Metric.preimage_ball_add_smul _ hR, mul_div_cancel_left₀ _ hR.ne']

omit [NeZero d] in
theorem essSup_rescale_halfBall
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ} :
    essSup (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
      essSup u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) := by
  rw [← mul_one_div R 2]
  simpa only [affine_preimage_ball_mul hR, Function.comp_def] using
    Measure.essSup_comp_add_smul volume x₀ hR.ne' (Metric.ball x₀ (R * (1 / 2))) u

omit [NeZero d] in
theorem essInf_rescale_halfBall
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ} :
    essInf (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
      essInf u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) := by
  rw [← mul_one_div R 2]
  simpa only [affine_preimage_ball_mul hR, Function.comp_def] using
    Measure.essInf_comp_add_smul volume x₀ hR.ne' (Metric.ball x₀ (R * (1 / 2))) u

omit [NeZero d] in
@[deprecated_arg hΩ _hΩ (since := "2026-12-15")]
theorem memH01_indicator_ball_of_closedBall_subset
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {φ : E → ℝ} (hφ0 : MemH01 φ (Metric.ball c r)) :
    MemH01 ((Metric.ball c r).indicator φ) Ω := by
  exact hφ0.indicator Metric.isOpen_ball.measurableSet (Metric.ball_subset_closedBall.trans hsub)

@[deprecated_arg hΩ _hΩ (since := "2026-12-15")]
noncomputable def ballIndicatorWitnessOn
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {c : E} {r : ℝ} {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r)) :
    MemW1pWitness 2 ((Metric.ball c r).indicator φ) Ω := by
  exact hφ0.zeroExtend Metric.isOpen_ball hφ Ω

omit [NeZero d] in
@[simp] private lemma ballIndicatorWitnessOn_weakGrad_apply
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r))
    (x : E) (i : Fin d) :
    (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ).weakGrad x i =
      (Metric.ball c r).indicator (fun y => hφ.weakGrad y i) x := by
  exact hφ0.zeroExtend_weakGrad_apply Metric.isOpen_ball hφ Ω x i

/-- Restricting the coefficients and the first input is dual to extending
a zero-boundary test by zero. This holds for every open subdomain. -/
theorem bilinFormOfCoeff_restrict_eq_zeroExtend
    {Ω W : Set E} (hW : IsOpen W) (hsub : W ⊆ Ω) (A : EllipticCoeff d Ω)
    {u v : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (hv0 : MemH01 v W) (hv : MemW1pWitness 2 v W) :
    bilinFormOfCoeff (A.restrict hsub) (hu.restrict hW hsub) hv =
      bilinFormOfCoeff A hu (hv0.zeroExtend hW hv Ω) := by
  have he : bilinFormIntegrandOfCoeff A hu (hv0.zeroExtend hW hv Ω) =
      W.indicator (bilinFormIntegrandOfCoeff (A.restrict hsub) (hu.restrict hW hsub) hv) := by
    funext x
    by_cases hx : x ∈ W <;>
      simp [bilinFormIntegrandOfCoeff, EllipticCoeff.restrict, MemW1pWitness.restrict, hx]
  rw [bilinFormOfCoeff, bilinFormOfCoeff, he, integral_indicator hW.measurableSet,
    Measure.restrict_restrict_of_subset hsub]

theorem bilinForm_ball_restrict_eq_zeroExtend
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    {φ : E → ℝ}
    (hφ0 : MemH01 φ (Metric.ball c r))
    (hφ : MemW1pWitness 2 φ (Metric.ball c r)) :
    bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub))
        (hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ =
      bilinFormOfCoeff A hu (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ) := by
  exact bilinFormOfCoeff_restrict_eq_zeroExtend Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hsub) A hu hφ0 hφ

noncomputable def MemW1pWitness.ofAeEq
    {Ω : Set E} {f g : E → ℝ}
    (hfg : f =ᵐ[volume.restrict Ω] g)
    (hw : MemW1pWitness 2 f Ω) :
    MemW1pWitness 2 g Ω := by
  exact hw.congr hfg

theorem IsSubsolution.congr_ae
    {Ω : Set E} {A : EllipticCoeff d Ω} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hsub : IsSubsolution A u) :
    IsSubsolution A v := by
  refine ⟨(hsub.1.someWitness.congr huv).memW1p, ?_⟩
  intro hv φ hφ hφw hn
  exact hsub.2 (hv.congr huv.symm) φ hφ hφw hn

theorem IsSupersolution.congr_ae
    {Ω : Set E} {A : EllipticCoeff d Ω} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hsuper : IsSupersolution A u) :
    IsSupersolution A v := by
  refine ⟨(hsuper.1.someWitness.congr huv).memW1p, ?_⟩
  intro hv φ hφ hφw hn
  exact hsuper.2 (hv.congr huv.symm) φ hφ hφw hn

theorem IsSolution.congr_ae
    {Ω : Set E} {A : EllipticCoeff d Ω} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hsol : IsSolution A u) :
    IsSolution A v := by
  exact ⟨hsol.1.congr_ae huv, hsol.2.congr_ae huv⟩

section Locality

variable {Ω W : Set (AmbientSpace d)} {A : EllipticCoeff d Ω} {u : AmbientSpace d → ℝ}

theorem IsSubsolution.neg (h : IsSubsolution A u) : IsSupersolution A (fun x => -u x) := by
  refine ⟨((h.1.someWitness.smul (-1)).congr
    (Filter.Eventually.of_forall fun x => neg_one_mul (u x))).memW1p, ?_⟩
  intro w φ hφ v hn
  have ht := h.2 ((w.smul (-1)).congr (v := u)
    (Filter.Eventually.of_forall fun x => by simp)) φ hφ v hn
  change bilinFormOfCoeff A (w.smul (-1)) v ≤ 0 at ht
  simpa only [bilinFormOfCoeff_smul_left, neg_one_mul, neg_nonpos] using ht

theorem IsSupersolution.neg (h : IsSupersolution A u) : IsSubsolution A (fun x => -u x) := by
  refine ⟨((h.1.someWitness.smul (-1)).congr
    (Filter.Eventually.of_forall fun x => neg_one_mul (u x))).memW1p, ?_⟩
  intro w φ hφ v hn
  have ht := h.2 ((w.smul (-1)).congr (v := u)
    (Filter.Eventually.of_forall fun x => by simp)) φ hφ v hn
  change 0 ≤ bilinFormOfCoeff A (w.smul (-1)) v at ht
  simpa only [bilinFormOfCoeff_smul_left, neg_one_mul, neg_nonneg] using ht

theorem IsSolution.neg (h : IsSolution A u) : IsSolution A (fun x => -u x) :=
  ⟨h.2.neg, h.1.neg⟩

/-- Extend each test by zero. The larger domain may be arbitrary and the
smaller open set may meet its boundary. -/
theorem IsSubsolution.restrict (hW : IsOpen W) (hsub : W ⊆ Ω) (h : IsSubsolution A u) :
    IsSubsolution (A.restrict hsub) u := by
  let w := h.1.someWitness
  refine ⟨(w.restrict hW hsub).memW1p, ?_⟩
  intro w' φ hφ v hn
  rw [bilinFormOfCoeff_eq_left hW _ w' (w.restrict hW hsub) v,
    bilinFormOfCoeff_restrict_eq_zeroExtend hW hsub A w hφ v]
  refine h.2 w _ (hφ.indicator hW.measurableSet hsub) _ fun x => ?_
  by_cases hx : x ∈ W <;> simp [hx, hn]

theorem IsSupersolution.restrict (hW : IsOpen W) (hsub : W ⊆ Ω) (h : IsSupersolution A u) :
    IsSupersolution (A.restrict hsub) u := by
  simpa only [neg_neg] using (h.neg.restrict hW hsub).neg

theorem IsSolution.restrict (hW : IsOpen W) (hsub : W ⊆ Ω) (h : IsSolution A u) :
    IsSolution (A.restrict hsub) u :=
  ⟨h.1.restrict hW hsub, h.2.restrict hW hsub⟩

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem IsSubsolution.sub_const (hΩ : IsOpen Ω) (h : IsSubsolution A u) (k : ℝ) :
    IsSubsolution A (fun x => u x - k) := by
  let w := h.1.someWitness.subConst hΩ k
  refine ⟨w.memW1p, ?_⟩
  intro w' φ hφ v hn
  rw [bilinFormOfCoeff_eq_left hΩ A w' w v]
  exact h.2 h.1.someWitness φ hφ v hn

theorem IsSupersolution.sub_const (hΩ : IsOpen Ω) (h : IsSupersolution A u) (k : ℝ) :
    IsSupersolution A (fun x => u x - k) := by
  simpa only [neg_sub_neg, neg_sub] using (h.neg.sub_const hΩ (-k)).neg

theorem IsSolution.sub_const (hΩ : IsOpen Ω) (h : IsSolution A u) (k : ℝ) :
    IsSolution A (fun x => u x - k) :=
  ⟨h.1.sub_const hΩ k, h.2.sub_const hΩ k⟩

end Locality

@[deprecated_arg hΩ _hΩ (since := "2026-12-16"),
  deprecated_arg hr _hr (since := "2026-12-16")]
theorem IsSubsolution.restrict_ball
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSubsolution A u) :
    IsSubsolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  exact hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)

@[deprecated_arg hΩ _hΩ (since := "2026-12-16"),
  deprecated_arg hr _hr (since := "2026-12-16")]
theorem IsSupersolution.restrict_ball
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSupersolution A u) :
    IsSupersolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  exact hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)

@[deprecated_arg hΩ _hΩ (since := "2026-12-16"),
  deprecated_arg hr _hr (since := "2026-12-16")]
theorem IsSolution.restrict_ball
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSolution A u) :
    IsSolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  exact hu.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)

theorem IsSubsolution.sub_const_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsub : IsSubsolution A u) (k : ℝ) :
    IsSubsolution A (fun x => u x - k) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact hsub.sub_const Metric.isOpen_ball k

theorem IsSupersolution.sub_const_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsuper : IsSupersolution A u) (k : ℝ) :
    IsSupersolution A (fun x => u x - k) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact hsuper.sub_const Metric.isOpen_ball k

@[deprecated_arg hr _hr (since := "2026-12-16")]
theorem IsSolution.sub_const_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsol : IsSolution A u) (k : ℝ) :
    IsSolution A (fun x => u x - k) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact hsol.sub_const Metric.isOpen_ball k

theorem IsSubsolution.neg_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    IsSupersolution A (fun x => -u x) := by
  exact hsub.neg

theorem IsSupersolution.neg_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsuper : IsSupersolution A u) :
    IsSubsolution A (fun x => -u x) := by
  exact hsuper.neg

@[deprecated_arg hr _hr (since := "2026-12-16")]
theorem IsSolution.neg_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsol : IsSolution A u) :
    IsSolution A (fun x => -u x) := by
  exact hsol.neg

end DeGiorgi
