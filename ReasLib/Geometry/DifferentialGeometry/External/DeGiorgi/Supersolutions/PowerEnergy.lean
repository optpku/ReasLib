/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.ForwardIteration.Basics

/-!
# Power estimates for positive supersolutions

The test exponent q − 1 is negative throughout q < 1. This puts forward and
inverse powers under the same energy inequality, with the same limit argument.
-/

open MeasureTheory Filter
open scoped Topology

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- The regularized energy estimate for any real exponent below one. -/
theorem superExactPowerCutoff_energy_le
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {q s C ε : ℝ}
    (hq : q < 1) (hε : 0 < ε)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hb : ∀ x, |η x| ≤ 1)
    (hg : ∀ x, ‖fderiv ℝ η x‖ ≤ C)
    (ht : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ w : MemW1pWitness 2 (superExactPowerCutoff η u ε (q / 2)) (Metric.ball (0 : E) s),
      MemW01p 2 (superExactPowerCutoff η u ε (q / 2)) (Metric.ball (0 : E) s) ∧
      (∫ x in Metric.ball (0 : E) s, ‖w.weakGrad x‖ ^ 2) ≤
        2 * C ^ 2 * (A.1.Λ * (q / (1 - q)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, superExactShiftPow ε q (u x) := by
  let Ω := Metric.ball (0 : E) s
  have hsub : Ω ⊆ Metric.ball (0 : E) 1 := Metric.ball_subset_ball hs1
  have hpow : q / 2 < 1 := by linarith
  have htest : q - 1 < 1 := by linarith
  let B := A.restrict hsub
  let hu₁ := hsuper.1.someWitness
  let hu := hu₁.restrict Metric.isOpen_ball hsub
  let w₁ := superExactPowerCutoffWitness hε hpow hu₁ hη hb hg ht
  let w := w₁.restrict Metric.isOpen_ball hsub
  let t₁ := superExactTestCutoffWitness hε htest hu₁ hη hb hg (ht.trans hsub)
  let t := t₁.restrict Metric.isOpen_ball hsub
  have hφ := superExactTestCutoff_memH01_on_ball hs hs1 hε htest hu₁ hη hb hg ht
  have hJ : 0 ≤ bilinFormOfCoeff B.1 hu t := by
    apply (hsuper.restrict Metric.isOpen_ball hsub).2 hu _ hφ
    intro x
    rw [superExactTestCutoff, superExactPowerCutoff_eq_mul_shiftPow, ← mul_assoc, ← sq]
    exact mul_nonneg (sq_nonneg _) (superExactShiftPow_nonneg hε)
  refine ⟨w, superExactPowerCutoff_memW01_on_ball hs hs1 hε hpow hu₁ hη hb hg ht, ?_⟩
  have hk := sub_pos.mpr hq
  have hj := integrable_bilinFormIntegrandOfCoeff B.1 hu t
  have hn : ∫ x in Ω, -bilinFormIntegrandOfCoeff B.1 hu t x ≤ 0 := by
    rw [integral_neg]
    exact neg_nonpos.mpr hJ
  refine w.energy_le_of_test (superExactShiftPow_integrableOn_ball hε hq hu)
    hj.neg hn (K := q ^ 2 / (1 - q)) (by positivity) ?_
  filter_upwards [B.1.coercive, B.1.mulVec_sq_le,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hco hf hx
  have hux := hu_pos x (hsub hx)
  have hc : ‖hu₁.weakGrad x‖ ^ 2 ≤
      inner ℝ (matMulE (B.1.a x) (hu₁.weakGrad x)) (hu₁.weakGrad x) := by
    simpa only [B.2, one_mul, real_inner_comm] using hco (hu₁.weakGrad x)
  have hw : ‖superFderivVec η x‖ ≤ C :=
    super_norm_fderivVec_eq_norm_fderiv.trans_le (hg x)
  have hG := superExactPowerCutoffWitness_norm_sq_le hε hpow hu₁ hη hb hg ht x
  rw [← super_norm_fderivVec_eq_norm_fderiv] at hG
  refine moser_energy_density_le (ψ := -superExactShiftPow ε (q - 1) (u x))
    A.1.Λ_pos hk (superExact_test_deriv_neg_pos hε hq hux) hc
    (by simpa only [real_inner_comm] using! hf (hu₁.weakGrad x)) hw
    (superExact_power_sq hε hux).le (by rw [neg_sq, superExact_test_ratio hε hq hux])
    (superExact_power_deriv_sq hε hq hux).le ?_ hG
  change _ = -bilinFormIntegrandOfCoeff A.1 hu₁ t₁ x
  rw [← superExactTestCutoff_core_eq A hε htest hu₁ hη hb hg (ht.trans hsub) hu_pos x]
  change _ + _ = -(_ * inner ℝ (matMulE (B.1.a x) (hu₁.weakGrad x)) (hu₁.weakGrad x) +
    _ * inner ℝ (matMulE (B.1.a x) (hu₁.weakGrad x)) (superFderivVec η x))
  ring

/-- The limiting estimate permits any representative agreeing with the
powered cutoff in the ball. -/
theorem IsSupersolution.exists_energy_le_rpow
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η v : E → ℝ} {q s C : ℝ}
    (hq : q < 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hi : IntegrableOn (fun x => u x ^ q) (Metric.ball (0 : E) s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hb : ∀ x, |η x| ≤ 1) (hg : ∀ x, ‖fderiv ℝ η x‖ ≤ C)
    (ht : tsupport η ⊆ Metric.ball (0 : E) s)
    (hv : ∀ x ∈ Metric.ball (0 : E) s, v x = η x * u x ^ (q / 2)) :
    ∃ w : MemW1pWitness 2 v (Metric.ball (0 : E) s),
      (∫ x in Metric.ball (0 : E) s, ‖w.weakGrad x‖ ^ 2) ≤
        2 * C ^ 2 * (A.1.Λ * (q / (1 - q)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, u x ^ q := by
  let Ω := Metric.ball (0 : E) s
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Ω] using measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := s)⟩
  have hsub : Ω ⊆ Metric.ball (0 : E) 1 := Metric.ball_subset_ball hs1
  have hm := (hsuper.1.someWitness.restrict Metric.isOpen_ball hsub).memLp.aestronglyMeasurable
  have hpos : ∀ᵐ x ∂volume.restrict Ω, 0 < u x :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => hu_pos x (hsub hx)
  refine exists_memW1pWitness_of_energy_le_add_rpow
    (v := fun n => superExactPowerCutoff η u (moserEpsSeq n) (q / 2))
    (fun n => ⟨(moserEpsSeq_pos n).le, moserEpsSeq_le_one n⟩) tendsto_moserEpsSeq hm hi
    (hpos.mono fun _ h => ⟨h.le, Or.inl h⟩) ?_ ?_ ?_
  · intro n
    filter_upwards [hpos] with x hx
    rw [superExactPowerCutoff_eq_mul_shiftPow, mul_pow, superExact_power_sq (moserEpsSeq_pos n) hx,
      superExactShiftPow_eq_shifted_of_nonneg (moserEpsSeq_pos n) hx.le]
    exact mul_le_of_le_one_left (by have := moserEpsSeq_pos n; positivity)
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  · filter_upwards [hpos, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
    have he : Tendsto (fun n => moserEpsSeq n + u x) atTop (𝓝 (u x)) := by
      simpa using tendsto_moserEpsSeq.add (tendsto_const_nhds (x := u x))
    simp only [superExactPowerCutoff_eq_mul_shiftPow,
      superExactShiftPow_eq_shifted_of_nonneg (moserEpsSeq_pos _) hx.le, hv x hmem]
    exact tendsto_const_nhds.mul (he.rpow_const (Or.inl hx.ne'))
  · intro n _
    obtain ⟨w, -, hw⟩ := superExactPowerCutoff_energy_le A hq (moserEpsSeq_pos n)
      hs hs1 hu_pos hsuper hη hb hg ht
    refine ⟨w, hw.trans_eq ?_⟩
    congr 1
    apply integral_congr_ae
    exact hpos.mono fun x hx => superExactShiftPow_eq_shifted_of_nonneg (moserEpsSeq_pos n) hx.le

/-- One signed bound for both the forward and reciprocal power cutoffs. -/
theorem IsSupersolution.energy_le_abs_rpow
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {q s C : ℝ}
    (hq : q < 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hi : IntegrableOn (fun x => |u x| ^ q) (Metric.ball (0 : E) s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hb : ∀ x, |η x| ≤ 1) (hg : ∀ x, ‖fderiv ℝ η x‖ ≤ C)
    (ht : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ w : MemW1pWitness 2 (superPowerCutoffFwd η u q) (Metric.ball (0 : E) s),
      (∫ x in Metric.ball (0 : E) s, ‖w.weakGrad x‖ ^ 2) ≤
        2 * C ^ 2 * (A.1.Λ * (q / (1 - q)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |u x| ^ q := by
  have he (x) (hx : x ∈ Metric.ball (0 : E) s) :=
    abs_of_pos (hu_pos x (Metric.ball_subset_ball hs1 hx))
  have heq : Set.EqOn (fun x => |u x| ^ q) (fun x => u x ^ q) (Metric.ball (0 : E) s) :=
    fun x hx => congrArg (· ^ q) (he x hx)
  rw [setIntegral_congr_fun measurableSet_ball heq]
  exact hsuper.exists_energy_le_rpow A hq hs hs1 hu_pos
    (hi.congr_fun heq measurableSet_ball) hη hb hg ht fun x hx => by
      rw [superPowerCutoffFwd, he x hx]

end DeGiorgi
