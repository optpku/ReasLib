/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.ForwardIteration.Basics

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.PowerEnergy
/-!
# Supersolutions Forward Energy

This module contains the forward low-power energy estimates for positive
supersolutions.
-/

noncomputable section


open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

@[deprecated_arg hp _hp (since := "2026-12-15"),
  deprecated_arg hpInt _hpInt (since := "2026-12-15")]
theorem superPowerCutoffFwd_energy_bound_reg
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη ε : ℝ}
    (_hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (_hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2
        (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s),
      MemW01p 2 (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow ε p (u x) ∂volume := by
  exact superExactPowerCutoff_energy_le A hp1 hε hs hs1 hu_pos hsuper hη hη_bound
    hη_grad_bound hη_sub_ball

theorem superExactFwd_energy_mainBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ n,
      let hwvBig : MemW1pWitness 2
          (superExactPowerCutoff η u (moserEpsSeq n) (p / 2))
          (Metric.ball (0 : E) 1) :=
        superExactPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := moserEpsSeq n) (a := p / 2) (s := s) (Cη := Cη)
          (moserEpsSeq_pos n) (by linarith) (hsuper.1.someWitness)
          hη hη_bound hη_grad_bound hη_sub_ball
      let hwv : MemW1pWitness 2
          (superExactPowerCutoff η u (moserEpsSeq n) (p / 2))
          (Metric.ball (0 : E) s) :=
        hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow (moserEpsSeq n) p (u x) ∂volume := by
  intro n _ w
  obtain ⟨v, -, hv⟩ :=
    superPowerCutoffFwd_energy_bound_reg hd A hp hp1 (moserEpsSeq_pos n) hs hs1 hu_pos hsuper
      hpInt hη hη_bound hη_grad_bound hη_sub_ball
  exact (w.integral_weakGrad_sq_eq Metric.isOpen_ball v).trans_le hv

@[deprecated_arg hd _hd (since := "2026-12-15"),
  deprecated_arg hp _hp (since := "2026-12-15")]
theorem superPowerCutoffFwd_memW1p_energy_of_supersolution_core
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (_hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoffFwd (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume := by
  exact hsuper.energy_le_abs_rpow A hp1 hs hs1 hu_pos hpInt hη hη_bound hη_grad_bound hη_sub_ball

theorem superPowerCutoffFwd_energy_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoffFwd (d := d) η u p) (Metric.ball (0 : E) s),
      MemW01p 2 (superPowerCutoffFwd (d := d) η u p) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  let v : E → ℝ := superPowerCutoffFwd (d := d) η u p
  have hv_support : tsupport v ⊆ Ω :=
    superPowerCutoffFwd_tsupport_subset (d := d) hη_sub_ball
  obtain ⟨hwv, henergy⟩ :=
    superPowerCutoffFwd_memW1p_energy_of_supersolution_core
      (d := d) hd A (u := u) (η := η) (p := p) (s := s) (Cη := Cη)
      hp hp1 hs hs1 hu_pos hsuper hpInt hη hη_bound hη_grad_bound hη_sub_ball
  have hv_compact : HasCompactSupport v :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  exact ⟨hwv, hwv.memW01p_of_hasCompactSupport (by simp) Metric.isOpen_ball
    hv_compact hv_support, henergy⟩

end DeGiorgi
