/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.WitnessConstruction

/-!
# Moser Pre-Estimate

This module contains the cutoff-power energy closeout and the auxiliary
concentric-ball pre-estimate `moser_preMoser`.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Hard nonlinear core of the Moser pre-estimate: build a `W^{1,2}` witness for
the cutoff-power `η · (u_+)^(p/2)` and prove the exact energy bound. The
zero-trace conclusion is derived separately from compact support. -/
theorem moser_powerCutoff_memW1p_energy_of_subsolution_core
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 1 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume := by
  exact moserPowerCutoff_memW1pWitness (d := d) hd A hp hs hs1 hsub hpInt hη hη_nonneg
    hη_bound hη_grad_bound hη_sub_ball

/-- Analytic core of the Moser pre-estimate: the cutoff-power
`η · (u_+)^(p/2)` belongs to `W₀^{1,2}` on the outer ball and satisfies the
exact energy bound needed for Sobolev. The only remaining nonlinear gap is the
construction of the underlying `W^{1,2}` witness and its energy bound. -/
theorem moser_powerCutoff_memW01p_energy_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 1 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      MemW01p 2 (moserPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  let v : E → ℝ := moserPowerCutoff (d := d) η u p
  have hv_support : tsupport v ⊆ Ω :=
    moserPowerCutoff_tsupport_subset (d := d) (u := u) (η := η) (p := p) hη_sub_ball
  obtain ⟨hwv, henergy⟩ :=
    moser_powerCutoff_memW1p_energy_of_subsolution_core
      (d := d) hd A (u := u) (η := η) (p := p) (s := s) (Cη := Cη)
      hp hs hs1 hsub hpInt hη hη_nonneg hη_bound hη_grad_bound hη_sub_ball
  have hv_compact : HasCompactSupport v :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  exact ⟨hwv, hwv.memW01p_of_hasCompactSupport (by simp) Metric.isOpen_ball
    hv_compact hv_support, henergy⟩

/-- Auxiliary concentric-ball estimate for the Moser iteration.

The representative upgrade to pointwise `sup` statements is deferred to
Chapter 07. -/
theorem moser_preMoser
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 1 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |max (u x) 0| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |max (u x) 0| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((CMoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (p - 1)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume) ^ (1 / p) := by
  refine reverseHolder_of_cutoff_energy (f := fun x => max (u x) 0)
    (K := A.1.Λ * (p / (p - 1)) ^ 2 + 1) hd (zero_lt_one.trans hp) hr hrs moser_energy_anchor_le
    (add_nonneg (mul_nonneg A.1.Λ_nonneg (sq_nonneg _)) zero_le_one) ?_
  intro η C hη hn hb hdη ht
  exact moser_powerCutoff_memW01p_energy_of_subsolution hd A hp (hr.trans hrs) hs1
    hsub hpInt hη hn hb hdη ht

end DeGiorgi
