/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.RegularizationSupport
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.Caccioppoli
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.PowerEnergy

/-!
# Supersolutions Inverse Energy

This module contains the inverse-power energy estimates for regularized
cutoffs, culminating in the core inverse energy bound.
-/

noncomputable section


open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

theorem superPowerCutoff_energy_bound_reg
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη ε : ℝ}
    (hp : 0 < p)
    (hε : 0 < ε)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2
        (superExactPowerCutoff η u ε (-(p / 2))) (Metric.ball (0 : E) s),
      MemW01p 2 (superExactPowerCutoff η u ε (-(p / 2))) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow ε (-p) (u x) ∂volume := by
  rw [← neg_div]
  simpa only [sub_neg_eq_add, div_pow, neg_sq] using
    superExactPowerCutoff_energy_le A (q := -p) (by linarith) hε hs hs1 hu_pos hsuper
      hη hη_bound hη_grad_bound hη_sub_ball

theorem superExactInv_energy_mainBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ n,
      let hwvBig : MemW1pWitness 2
          (superExactPowerCutoff η u (moserEpsSeq n) (-(p / 2)))
          (Metric.ball (0 : E) 1) :=
        superExactPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := moserEpsSeq n) (a := -(p / 2)) (s := s) (Cη := Cη)
          (moserEpsSeq_pos n) (by linarith) (hsuper.1.someWitness)
          hη hη_bound hη_grad_bound hη_sub_ball
      let hwv : MemW1pWitness 2
          (superExactPowerCutoff η u (moserEpsSeq n) (-(p / 2)))
          (Metric.ball (0 : E) s) :=
        hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow (moserEpsSeq n) (-p) (u x) ∂volume := by
  intro n _ w
  obtain ⟨v, -, hv⟩ :=
    superPowerCutoff_energy_bound_reg hd A hp (moserEpsSeq_pos n) hs hs1 hu_pos hsuper
      hη hη_bound hη_grad_bound hη_sub_ball
  exact (w.integral_weakGrad_sq_eq Metric.isOpen_ball v).trans_le hv

@[deprecated_arg hd _hd (since := "2026-12-15")]
theorem superPowerCutoff_memW1p_energy_of_supersolution_core
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume := by
  rw [superPowerCutoff_eq_fwd_neg]
  simp only [abs_inv, Real.inv_rpow (abs_nonneg _)] at hpInt ⊢
  simpa only [Real.rpow_neg (abs_nonneg _), sub_neg_eq_add, neg_div, neg_sq] using
    hsuper.energy_le_abs_rpow A (q := -p) (by linarith) hs hs1 hu_pos
      (by simpa only [Real.rpow_neg (abs_nonneg _)] using hpInt) hη hη_bound hη_grad_bound hη_sub_ball

theorem superPowerCutoff_energy_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      MemW01p 2 (superPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  let v : E → ℝ := superPowerCutoff (d := d) η u p
  have hv_support : tsupport v ⊆ Ω :=
    superPowerCutoff_tsupport_subset (d := d) (u := u) (η := η) (p := p) hη_sub_ball
  obtain ⟨hwv, henergy⟩ :=
    superPowerCutoff_memW1p_energy_of_supersolution_core
      (d := d) hd A (u := u) (η := η) (p := p) (s := s) (Cη := Cη)
      hp hs hs1 hu_pos hsuper hpInt hη hη_bound hη_grad_bound hη_sub_ball
  have hv_compact : HasCompactSupport v :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  exact ⟨hwv, hwv.memW01p_of_hasCompactSupport (by simp) Metric.isOpen_ball
    hv_compact hv_support, henergy⟩

end DeGiorgi
