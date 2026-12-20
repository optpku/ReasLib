/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.RegularizedEnergy
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakCompactness

/-!
# Moser Witness Construction

This module constructs the limiting power-cutoff witness from the exact-on-support regularized
witnesses.
-/

noncomputable section

open MeasureTheory Filter

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Localize the positive part at a fixed qualitative bound, then remove the
regularization by lower semicontinuity of the Dirichlet integral. -/
theorem moserPowerCutoff_memW1pWitness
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
  classical
  let Ω : Set E := Metric.ball (0 : E) s
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) := MemW1p.someWitness hsub.1
  obtain ⟨N0, hN0_pos, hqual0⟩ :=
    qualitative_bound_on_tsupport_of_subsolution
      (d := d) hd A (u := u) (η := η) (s := s) hs hs1 hsub hu1 hη_sub_ball
  let N : ℝ := N0 + 1
  have hN_pos : 0 < N := by
    dsimp [N]
    linarith
  have hN : 0 ≤ N := hN_pos.le
  have hqual :
      ∀ᵐ x ∂(volume.restrict Ω),
        x ∈ tsupport η → max (u x) 0 < N := by
    filter_upwards [hqual0] with x hx hxη
    dsimp [N]
    linarith [hx hxη]
  let v := fun n => moserExactRegPowerCutoff η u (moserEpsSeq n) N p
  have hu := hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have hm : AEStronglyMeasurable (fun x => |max (u x) 0|) (volume.restrict Ω) :=
    (hu.memLp.aemeasurable.max aemeasurable_const).norm.aestronglyMeasurable
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Ω] using measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := s)⟩
  refine exists_memW1pWitness_of_energy_le_add_rpow (v := v)
    (fun n => ⟨(moserEpsSeq_pos n).le, moserEpsSeq_le_one n⟩) tendsto_moserEpsSeq hm hpInt
    (Eventually.of_forall fun x => ⟨abs_nonneg _, Or.inr (by linarith)⟩) ?_ ?_ ?_
  · intro n
    filter_upwards [hqual] with x hx
    unfold v moserExactRegPowerCutoff
    by_cases h : x ∈ tsupport η
    · rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hη_bound x) 2)).trans
        (moserExactRegPow_sq_le_rpow_of_support_bound (moserEpsSeq_pos n) hp (hx h))
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      exact Real.rpow_nonneg (add_nonneg (moserEpsSeq_pos n).le (abs_nonneg _)) _
  · exact hqual.mono fun x hx =>
      moserExactRegPowerCutoff_tendsto_powerCutoff_of_support_bound hp hx
  · intro n hi
    let w := moserExactRegPowerCutoffWitness (N := N) (p := p) (moserEpsSeq_pos n) hN hu1
      hη hη_bound hη_grad_bound
    exact ⟨w.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1),
      moser_exact_regularized_energy_bound_of_le A hp hs1 (moserEpsSeq_pos n) hN hsub hu1 hη
        hη_nonneg hη_bound hη_grad_bound hη_sub_ball hqual hi⟩

end DeGiorgi
