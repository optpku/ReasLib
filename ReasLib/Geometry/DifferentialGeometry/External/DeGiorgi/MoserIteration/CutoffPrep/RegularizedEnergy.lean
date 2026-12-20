/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
-- Modified 2026-08-20: made a regularized-energy factor rearrangement explicit
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.MoserIteration.CutoffPrep.RegularizedWitnesses

/-!
# Moser Regularized Energy

This module contains the regularized energy estimates for the Chapter 06 Moser iteration,
including the exact-regularized main-ball bounds.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Pointwise gradient norm bound for the regularized powered cutoff.
Extracted as a standalone lemma to keep the surrounding proof context small. -/
lemma moserRegPowerCutoffWitness_norm_sq_le
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) :
    ‖(moserRegPowerCutoffWitness (d := d) (p := p)
      hs hs1 hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (moserRegPow ε N p) (min (max (u x) 0) N)) ^ 2 *
        ‖(moserClippedPosPartWitness (d := d) (u := u) hs hs1 hN hu1).weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 *
        (moserRegPow ε N p (min (max (u x) 0) N)) ^ 2) := by
  apply norm_sq_le_of_apply_eq_mul_add_fderiv
  intro i
  rw [moserRegPowerCutoffWitness_grad, mul_assoc]
  rfl

/-- For `0 ≤ t ≤ N`, the smooth clip satisfies `moserSmoothClip ε N t ≤ t`.
This uses the fact that `σ₁(N+1-t) = 1` when `t ≤ N` (since `N+1-t ≥ 1`),
so the formula reduces to `t · σ₀(t/ε)` which is `≤ t`. -/
theorem moserSmoothClip_le_of_nonneg_le_N
    {ε N t : ℝ} (_hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserSmoothClip ε N t ≤ t := by
  let _ := _hε
  let _ := _hN
  have hσ₁ : Real.smoothTransition (N + 1 - t) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp only [moserSmoothClip, hσ₁, mul_one, sub_self, mul_zero, add_zero]
  exact mul_le_of_le_one_right ht0 (Real.smoothTransition.le_one _)

/-- For `0 ≤ t ≤ N`, the smooth clip is nonneg. -/
theorem moserSmoothClip_nonneg_of_nonneg_le_N
    {ε N t : ℝ} (_hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    0 ≤ moserSmoothClip ε N t := by
  let _ := _hε
  let _ := _hN
  have hσ₁ : Real.smoothTransition (N + 1 - t) = 1 := by
    apply Real.smoothTransition.one_of_one_le; linarith
  simp only [moserSmoothClip, hσ₁, mul_one, sub_self, mul_zero, add_zero]
  exact mul_nonneg ht0 (Real.smoothTransition.nonneg _)

/-- `moserRegPow ε N p t` is nonneg for `0 ≤ t ≤ N` and `0 ≤ p`. -/
theorem moserRegPow_nonneg_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 0 ≤ p) :
    0 ≤ moserRegPow ε N p t := by
  dsimp [moserRegPow]
  apply sub_nonneg.mpr
  have hclip_nn : 0 ≤ moserSmoothClip ε N t :=
    moserSmoothClip_nonneg_of_nonneg_le_N (ε := ε) (N := N) hε hN ht0 htN
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)

/-- `moserRegPow ε N p t ≤ (ε + t) ^ (p / 2)` for `0 ≤ t ≤ N`, since
`moserRegPow t = (ε + clip(t))^{p/2} - ε^{p/2}` and `ε^{p/2} ≥ 0`. -/
theorem moserRegPow_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 0 < p) :
    moserRegPow ε N p t ≤ (ε + t) ^ (p / 2) := by
  dsimp [moserRegPow]
  have hclip_le : moserSmoothClip ε N t ≤ t :=
    moserSmoothClip_le_of_nonneg_le_N (ε := ε) (N := N) hε hN ht0 htN
  have hclip_nn : 0 ≤ moserSmoothClip ε N t :=
    moserSmoothClip_nonneg_of_nonneg_le_N (ε := ε) (N := N) hε hN ht0 htN
  have h1 : (ε + moserSmoothClip ε N t) ^ (p / 2) ≤ (ε + t) ^ (p / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ε) (p / 2)]

/-- `moserRegPow ε N p t ^ 2 ≤ (ε + t) ^ p` for `0 ≤ t ≤ N` and `1 < p`.
Since `0 ≤ moserRegPow ≤ (ε + t)^{p/2}`, squaring gives `≤ ((ε + t)^{p/2})^2 = (ε + t)^p`. -/
theorem moserRegPow_sq_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 1 < p) :
    moserRegPow ε N p t ^ 2 ≤ (ε + t) ^ p := by
  have hp0 : 0 < p := by linarith
  have hle : moserRegPow ε N p t ≤ (ε + t) ^ (p / 2) :=
    moserRegPow_le_rpow_of_nonneg_le_N hε hN ht0 htN hp0
  have hnn : 0 ≤ moserRegPow ε N p t :=
    moserRegPow_nonneg_of_nonneg_le_N hε hN ht0 htN (by linarith)
  have hbase : 0 ≤ ε + t := by linarith
  calc moserRegPow ε N p t ^ 2
      ≤ ((ε + t) ^ (p / 2)) ^ 2 := sq_le_sq' (by linarith) hle
    _ = (ε + t) ^ p := by
        rw [← Real.rpow_natCast ((ε + t) ^ (p / 2)) 2, ← Real.rpow_mul hbase]
        congr 1; ring

theorem moserExactReg_core_eq_ae
    {Ω : Set E}
    (Aρ : NormalizedEllipticCoeff d Ω)
    {u η : E → ℝ} {p Cη ε N : ℝ}
    [DecidablePred fun x => x ∈ tsupport η]
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    let huρ : MemW1pWitness 2 u Ω := hu1.restrict hΩ hsub
    let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
      moserPosPartWitnessUnitBall (d := d) (u := u) hu1
    let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
      hwPosBig.restrict hΩ hsub
    let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
      moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
        (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
    let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
      hwφBig.restrict hΩ hsub
    let ψ : E → ℝ := fun x => moserExactRegTestPow ε N p (max (u x) 0)
    let ψd : E → ℝ := fun x =>
      if x ∈ tsupport η then
        deriv (moserExactRegTestPow ε N p) (max (u x) 0)
      else 1
    let Equad : E → ℝ := bilinFormIntegrandOfCoeff Aρ.1 hwPos hwPos
    let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
    let crossInner : E → ℝ := fun x =>
      (2 * η x * ψ x) *
        inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x)
    let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
    coreIntegrand =ᵐ[volume.restrict Ω] bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ := by
  classical
  let huρ : MemW1pWitness 2 u Ω := hu1.restrict hΩ hsub
  let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
    moserPosPartWitnessUnitBall (d := d) (u := u) hu1
  let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
    hwPosBig.restrict hΩ hsub
  let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
    moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
  let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
    hwφBig.restrict hΩ hsub
  let ψ : E → ℝ := fun x => moserExactRegTestPow ε N p (max (u x) 0)
  let ψd : E → ℝ := fun x =>
    if x ∈ tsupport η then
      deriv (moserExactRegTestPow ε N p) (max (u x) 0)
    else 1
  let Equad : E → ℝ := bilinFormIntegrandOfCoeff Aρ.1 hwPos hwPos
  let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
  let crossInner : E → ℝ := fun x =>
    (2 * η x * ψ x) *
      inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x)
  let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
  change coreIntegrand =ᵐ[volume.restrict Ω] bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ
  have hsuper_ρ_raw :=
    moserPosPartWitness_restrict_grad_eq_on_pos
      (d := d) (Ω := Ω) (u := u) hΩ hsub hu1
  have hsublevel_ρ_raw :=
    moserPosPartWitness_restrict_grad_zero_on_nonpos
      (d := d) (Ω := Ω) (u := u) hΩ hsub hu1
  have hpos_cases_ρ := hsuper_ρ_raw.and hsublevel_ρ_raw
  refine hpos_cases_ρ.mono ?_
  intro x hx
  rcases hx with ⟨hsuperx, hsublevelx⟩
  by_cases hx : x ∈ tsupport η
  · by_cases hux : 0 < u x
    · have hgrad_eq : huρ.weakGrad x = hwPos.weakGrad x := by
        change
          (hu1.restrict hΩ hsub).weakGrad x =
            ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x
        exact (hsuperx hux).symm
      have hψd_eq : ψd x = deriv (moserExactRegTestPow ε N p) (max (u x) 0) := by
        simp [ψd, hx]
      have hφformula :
          hwφ.weakGrad x =
            (2 * η x * ψ x) • moserFderivVec η x +
              (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) • hwPos.weakGrad x := by
        apply PiLp.ext
        intro i
        change hwφBig.weakGrad x i =
          (2 * η x * ψ x) * moserFderivVec η x i +
            (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
              hwPosBig.weakGrad x i
        simpa [ψ, moserFderivVec_apply, hwφBig, hwPosBig, mul_assoc, mul_left_comm, mul_comm] using
          (moserExactRegTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
            (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i)
      symm
      calc
        bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x
            = inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x))
                ((2 * η x * ψ x) • moserFderivVec η x +
                  (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) •
                    hwPos.weakGrad x) := by
                rw [bilinFormIntegrandOfCoeff, hgrad_eq, hφformula]
        _ = (2 * η x * ψ x) *
              inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (moserFderivVec η x) +
            (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
              inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (hwPos.weakGrad x) := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = crossInner x + leftTerm x := by
              dsimp [crossInner, leftTerm, Equad, bilinFormIntegrandOfCoeff]
              rw [hψd_eq]
        _ = coreIntegrand x := by
              dsimp [coreIntegrand]
              ring
    · have hunonpos : u x ≤ 0 := not_lt.mp hux
      have hgrad_zero : hwPos.weakGrad x = 0 := by
        change
          ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x = 0
        exact hsublevelx hunonpos
      have hψ_zero : ψ x = 0 := by
        simp [ψ, max_eq_right hunonpos, moserExactRegTestPow_zero (ε := ε) (N := N) (p := p) hε hN]
      have hEquad_zero : Equad x = 0 := by
        simp [Equad, bilinFormIntegrandOfCoeff, hgrad_zero]
      have hφgrad_zero : hwφ.weakGrad x = 0 := by
        have hφformula :
            hwφ.weakGrad x =
              (2 * η x * ψ x) • moserFderivVec η x +
                (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) • hwPos.weakGrad
                  x := by
          apply PiLp.ext
          intro i
          change hwφBig.weakGrad x i =
            (2 * η x * ψ x) * moserFderivVec η x i +
              (η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0)) *
                hwPosBig.weakGrad x i
          simpa [ψ, moserFderivVec_apply, hwφBig, hwPosBig, mul_assoc, mul_left_comm, mul_comm]
            using
            (moserExactRegTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
              (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i)
        rw [hφformula, hgrad_zero, hψ_zero]
        simp
      symm
      calc
        bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x = 0 := by
          rw [bilinFormIntegrandOfCoeff, hφgrad_zero]
          simp
        _ = coreIntegrand x := by
          dsimp [coreIntegrand, leftTerm, crossInner]
          rw [hEquad_zero, hψ_zero]
          simp
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hφgrad_zero : hwφ.weakGrad x = 0 := by
      apply PiLp.ext
      intro i
      have hformula :
          hwφ.weakGrad x i =
            2 * η x * (fderiv ℝ η x) (EuclideanSpace.single i 1) *
              moserExactRegTestPow ε N p (max (u x) 0) +
            η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0) *
              hwPosBig.weakGrad x i := by
        change hwφBig.weakGrad x i = _
        exact moserExactRegTestCutoffWitness_grad
          (d := d) (u := u) (η := η) (ε := ε) (N := N)
          (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i
      rw [hformula]
      have hfdi_zero :
          (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
        exact fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := tsupport η) (_hf := hη) (hsub := subset_rfl) hx i
      simp [hηx, hfdi_zero]
    symm
    calc
      bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ x = 0 := by
        rw [bilinFormIntegrandOfCoeff, hφgrad_zero]
        simp
      _ = coreIntegrand x := by
        dsimp [coreIntegrand, leftTerm, crossInner]
        rw [hηx]
        ring

/-- The pointwise estimate behind all three power tests. The signed test
integrand J has nonpositive integral. Keeping it intact avoids integrability
assumptions on the individual mixed terms. -/
theorem moser_energy_density_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Λ p k η ψ D P B C H J : ℝ} {G v F w : V}
    (hΛ : 0 < Λ) (hk : 0 < k) (hD : 0 < D)
    (hcoer : ‖v‖ ^ 2 ≤ inner ℝ F v) (hcoeff : ‖F‖ ^ 2 ≤ Λ * inner ℝ F v)
    (hw : ‖w‖ ≤ C) (hP : P ^ 2 ≤ H) (hψ : ψ ^ 2 / D ≤ H / k)
    (hB : B ^ 2 ≤ p ^ 2 / (4 * k) * D)
    (hJ : η ^ 2 * D * inner ℝ F v + (2 * η * ψ) * inner ℝ F w = J)
    (hG : ‖G‖ ^ 2 ≤ 2 * (η ^ 2 * B ^ 2 * ‖v‖ ^ 2) + 2 * (‖w‖ ^ 2 * P ^ 2)) :
    ‖G‖ ^ 2 ≤ 2 * C ^ 2 * (Λ * (p / k) ^ 2 + 1) * H + p ^ 2 / k * J := by
  have hH := (sq_nonneg _).trans hP
  have hC := (norm_nonneg _).trans hw
  have hcross : |(2 * η * ψ) * inner ℝ F w| ≤ 2 * |η| * |ψ| * C * ‖F‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc _ C, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm F w).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (by positivity)
  have hYoung := moser_weighted_pointwise_core (η := |η|) (ζ := C) (ψ := ψ) hΛ hD
    (M := ‖F‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
    (Q := inner ℝ F v)
  rw [sq_abs, sq_abs, abs_of_nonneg (norm_nonneg _)] at hYoung
  have hleft : η ^ 2 * D * inner ℝ F v ≤ 2 * J + 4 * Λ * C ^ 2 * (H / k) := by
    have hlow := (neg_le_abs _).trans (hcross.trans hYoung)
    linarith only [hJ, hlow, mul_le_mul_of_nonneg_left hψ
      (show 0 ≤ 2 * Λ * C ^ 2 by positivity)]
  have hterm : η ^ 2 * B ^ 2 * ‖v‖ ^ 2 ≤
      p ^ 2 / (4 * k) * (2 * J + 4 * Λ * C ^ 2 * (H / k)) := by
    calc
      _ ≤ η ^ 2 * (p ^ 2 / (4 * k) * D) * inner ℝ F v := by gcongr
      _ = p ^ 2 / (4 * k) * (η ^ 2 * D * inner ℝ F v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  refine hG.trans ((add_le_add (mul_le_mul_of_nonneg_left hterm zero_le_two)
    (show 2 * (‖w‖ ^ 2 * P ^ 2) ≤ 2 * (C ^ 2 * H) by gcongr)).trans_eq ?_)
  field_simp
  ring

omit [NeZero d] in
/-- Integrate a pointwise comparison modulo a test with nonpositive integral. -/
theorem MemW1pWitness.energy_le_of_test {Ω : Set E} {v H J : E → ℝ} {L K : ℝ}
    (w : MemW1pWitness 2 v Ω) (hH : IntegrableOn H Ω) (hJ : IntegrableOn J Ω)
    (ht : ∫ x in Ω, J x ≤ 0) (hK : 0 ≤ K)
    (hle : ∀ᵐ x ∂volume.restrict Ω, ‖w.weakGrad x‖ ^ 2 ≤ L * H x + K * J x) :
    ∫ x in Ω, ‖w.weakGrad x‖ ^ 2 ≤ L * ∫ x in Ω, H x := by
  have h := integral_mono_ae w.weakGrad_norm_memLp.integrable_sq
    ((hH.const_mul L).add (hJ.const_mul K)) hle
  simp only [Pi.add_apply] at h
  rw [integral_add (hH.const_mul L) (hJ.const_mul K), integral_const_mul,
    integral_const_mul] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hK ht))

/-- The support condition alone suffices for restricting the subsolution
and using the regularized test. The outer radius may equal one. -/
theorem moser_exact_regularized_energy_bound_of_le
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη ε N : ℝ}
    (hp : 1 < p)
    (hρ1 : ρ ≤ 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : IntegrableOn (fun x => (ε + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    let hwReg := moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := ε) (N := N) (p := p) (Cη := Cη)
      hε hN hu1 hη hη_bound hη_grad_bound
    ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
      2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
        ∫ x in Metric.ball (0 : E) ρ, (ε + |max (u x) 0|) ^ p ∂volume := by
  classical
  intro hwReg
  let Ω : Set E := Metric.ball (0 : E) ρ
  let μ : Measure E := volume.restrict Ω
  have hball_sub : Ω ⊆ Metric.ball (0 : E) 1 :=
    Metric.ball_subset_ball hρ1
  let Aρ := A.restrict hball_sub
  let huρ : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball hball_sub
  let hwPosBig : MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) :=
    moserPosPartWitnessUnitBall (d := d) (u := u) hu1
  let hwPos : MemW1pWitness 2 (fun x => max (u x) 0) Ω :=
    hwPosBig.restrict Metric.isOpen_ball hball_sub
  let hwφBig : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) 1) :=
    moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound
  let hwφ : MemW1pWitness 2 (moserExactRegTestCutoff η u ε N p) Ω :=
    hwφBig.restrict Metric.isOpen_ball hball_sub
  let hwRegρ : MemW1pWitness 2 (moserExactRegPowerCutoff η u ε N p) Ω :=
    hwReg.restrict Metric.isOpen_ball hball_sub
  have hsubρ : IsSubsolution Aρ.1 u := hsub.restrict Metric.isOpen_ball hball_sub
  have hφ0 : MemH01 (moserExactRegTestCutoff η u ε N p) Ω := by
    have hsupport : tsupport (moserExactRegTestCutoff η u ε N p) ⊆ Ω :=
      (tsupport_mul_subset_left (f := η)
        (g := fun x => η x * moserExactRegTestPow ε N p (max (u x) 0))).trans hη_sub_ball
    exact hwφ.memW01p_of_hasCompactSupport (by simp) Metric.isOpen_ball
      (hasCompactSupport_of_tsupport_subset_ball hsupport) hsupport
  have hsub_test :
      bilinFormOfCoeff Aρ.1 huρ hwφ ≤ 0 := by
    exact hsubρ.2 huρ _ hφ0 hwφ
      (moserExactRegTestCutoff_nonneg_global (u := u) (η := η) (ε := ε) (N := N) (p := p)
        hε hN hp hη_nonneg)
  have hk := sub_pos.mpr hp
  have hΛ := Aρ.1.Λ_pos
  refine hwRegρ.energy_le_of_test hpInt (integrable_bilinFormIntegrandOfCoeff Aρ.1 huρ hwφ)
    hsub_test (K := p ^ 2 / (p - 1)) (by positivity) ?_
  have he := moserExactReg_core_eq_ae Aρ (p := p) Metric.isOpen_ball hball_sub hu1
    hε hN hη hη_bound hη_grad_bound
  filter_upwards [hqual, he, Aρ.1.coercive, Aρ.1.mulVec_sq_le,
    hwRegρ.weakGrad_zero_on_zeroSet Metric.isOpen_ball (by norm_num),
    hwφ.weakGrad_zero_on_zeroSet Metric.isOpen_ball (by norm_num)] with x hx heq hco hf hz hz'
  by_cases h : η x = 0 ∨ u x ≤ 0
  · have hv : moserExactRegPowerCutoff η u ε N p x = 0 ∧
        moserExactRegTestCutoff η u ε N p x = 0 := by
      rcases h with h | h
      · simp [moserExactRegPowerCutoff, moserExactRegTestCutoff, h]
      · simp [moserExactRegPowerCutoff, moserExactRegTestCutoff, max_eq_right h,
          moserExactRegPow_zero hε hN, moserExactRegTestPow_zero hε hN]
    rw [hz hv.1, bilinFormIntegrandOfCoeff, hz' hv.2, inner_zero_right, mul_zero, add_zero,
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have := A.1.Λ_pos
    positivity
  obtain ⟨hηx, hux⟩ := not_or.mp h
  have hxs : x ∈ tsupport η := subset_tsupport η hηx
  have ht := hx hxs
  have hd := moserExactRegTestPow_deriv_pos_of_support_bound hε hp ht
  have hG := moserExactRegPowerCutoffWitness_norm_sq_le (p := p) hε hN hu1 hη hη_bound
    hη_grad_bound x
  rw [← moser_norm_fderivVec_eq_norm_fderiv] at hG
  have hw : ‖moserFderivVec η x‖ ≤ Cη :=
    moser_norm_fderivVec_eq_norm_fderiv.trans_le (hη_grad_bound x)
  have hc : ‖hwPos.weakGrad x‖ ^ 2 ≤
      inner ℝ (matMulE (Aρ.1.a x) (hwPos.weakGrad x)) (hwPos.weakGrad x) := by
    simpa only [Aρ.2, one_mul, real_inner_comm] using hco (hwPos.weakGrad x)
  refine moser_energy_density_le hΛ hk hd hc (by
      simpa only [real_inner_comm] using! hf (hwPos.weakGrad x)) hw
    (moserExactRegPow_sq_le_rpow_of_support_bound hε hp ht)
    (moserExactRegTestPow_sq_div_deriv_le_rpow_of_support_bound hε hp ht)
    (moserExactRegPow_deriv_sq_le_const_mul_testDeriv hε hp
      (lt_max_of_lt_left (lt_of_not_ge hux)) ht) ?_ hG
  simp only [hxs, ↓reduceIte] at heq
  exact heq

@[deprecated_arg hρ _hρ (since := "2026-12-16")]
theorem moser_exact_regularized_energy_bound
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη ε N : ℝ}
    (hp : 1 < p)
    (_hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : IntegrableOn (fun x => (ε + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    let hwReg := moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := ε) (N := N) (p := p) (Cη := Cη)
      hε hN hu1 hη hη_bound hη_grad_bound
    ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
      2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
        ∫ x in Metric.ball (0 : E) ρ, (ε + |max (u x) 0|) ^ p ∂volume := by
  exact moser_exact_regularized_energy_bound_of_le A hp hρ1.le hε hN hsub hu1 hη
    hη_nonneg hη_bound hη_grad_bound hη_sub_ball hqual hpInt

theorem moser_regularized_energy_bound
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη ε N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : IntegrableOn (fun x => (ε + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    let hwReg := moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := ε) (N := N) (p := p) (Cη := Cη)
      hε hN hu1 hη hη_bound hη_grad_bound
    ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
      2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
        ∫ x in Metric.ball (0 : E) ρ, (ε + |max (u x) 0|) ^ p ∂volume := by
  simpa using
    moser_exact_regularized_energy_bound
      (d := d) A (u := u) (η := η) (p := p) (ρ := ρ) (Cη := Cη) (ε := ε) (N := N)
      hp hρ hρ1 hε hN hsub hu1 hη hη_nonneg hη_bound hη_grad_bound hη_sub_ball hqual hpInt

theorem moserExactReg_energy_mainBall
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : ∀ n,
      IntegrableOn (fun x => (moserEpsSeq n + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    ∀ n,
      let hwReg :=
        moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := moserEpsSeq n) (N := N) (p := p) (Cη := Cη)
          (moserEpsSeq_pos n) hN hu1 hη hη_bound hη_grad_bound
      ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) ρ, (moserEpsSeq n + |max (u x) 0|) ^ p ∂volume := by
  intro n
  exact
    moser_regularized_energy_bound
      (d := d) (A := A) (u := u) (η := η) (p := p) (ρ := ρ)
      (Cη := Cη) (ε := moserEpsSeq n) (N := N)
      (hp := hp) (hρ := hρ) (hρ1 := hρ1) (hε := moserEpsSeq_pos n) (hN := hN)
      (hsub := hsub) (hu1 := hu1) (hη := hη) (hη_nonneg := hη_nonneg)
      (hη_bound := hη_bound) (hη_grad_bound := hη_grad_bound)
      (hη_sub_ball := hη_sub_ball) (hqual := hqual) (hpInt := hpInt n)

end DeGiorgi
