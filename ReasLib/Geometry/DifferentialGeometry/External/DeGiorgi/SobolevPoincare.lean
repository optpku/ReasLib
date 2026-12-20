/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.MeasureTheory.Function.LpSpace.Average
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Poincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtensionEstimates

/-!
# Chapter 02: Sobolev-Poincare On The Unit Ball

For `1 < p < d` and `u ∈ W^{1,p}(B₁)`, we prove:

  ‖u − ū‖_{L^{p*}(B₁)} ≤ C(d,p) ‖∇u‖_{L^p(B₁)}

where `p* = dp/(d − p)` is the Sobolev conjugate exponent and `ū` is the
mean value of `u` over the unit ball.

## Proof strategy

1. Mean subtraction: form `v = u − ū` in `W^{1,p}(B₁)` with the same gradient.
2. Extension: `unitBallExtension(v)` gives a compactly supported
   `W^{1,p}(ℝ^d)` function agreeing with `v` on `B₁`.
3. Whole-space Sobolev: apply GNS to the extension.
4. Restriction: restrict the `L^{p*}` norm back to `B₁`.
5. Gradient absorption: extension gradient bound + Poincare.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Constants -/

/-- Intermediate constant for the extension gradient bound. -/
private noncomputable def C_extensionGrad (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  1 + CUnitBallExtensionGrad d p * (ENNReal.ofReal (CPoincVal d) + 1)

/-- The Sobolev-Poincare constant on the unit ball. -/
noncomputable def CSobolevPoincare (d : ℕ) [NeZero d] (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (CGns d p) * C_extensionGrad d p

/-! ## Subtracting constants -/

/-- Subtracting a constant from a `W^{1,p}` witness on the unit ball preserves
membership and leaves the weak gradient unchanged. -/
noncomputable def memW1pWitnessSubConstUnitBall
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1))
    (c : ℝ) :
    MemW1pWitness (ENNReal.ofReal p) (fun x => u x - c) (Metric.ball (0 : E) 1) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.lt_top⟩
  exact hw.subConst_of_one_le (by simpa using ENNReal.ofReal_le_ofReal hp.le) isOpen_ball c

omit [NeZero d] in
/-- The weak gradient of the subtracted witness equals the original weak
gradient. -/
theorem memW1pWitness_sub_const_unitBall_weakGrad
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) (c : ℝ) :
    (memW1pWitnessSubConstUnitBall hp hw c).weakGrad = hw.weakGrad := by
  rfl

/-- Jensen's inequality in the former real-valued formulation. -/
@[deprecated_arg hp_top _hp_top (since := "2026-12-15"),
  deprecated_arg hf _hf (since := "2026-12-15")]
theorem eLpNorm_const_average_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (_hp_top : p ≠ ⊤)
    {f : α → ℝ} (_hf : Integrable f μ) :
    eLpNorm (fun _ => ⨍ x, f x ∂μ) p μ ≤ eLpNorm f p μ := by
  exact MeasureTheory.eLpNorm_const_average_le hp f

/-- Weak Poincaré inequality on every convex subset of the approximation
domain. Only the diameter and the dimension enter the estimate. -/
theorem MemW1pWitness.eLpNorm_sub_average_le_on_convex {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {u : E → ℝ} (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    {s : Set E} (hs : MeasurableSet s) (hc : Convex ℝ s)
    (hsub : s ⊆ Ω) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    eLpNorm (fun x => u x - ⨍ y in s, u y) (ENNReal.ofReal p) (volume.restrict s) ≤
      ENNReal.ofReal (lineMapIntegralFactor d ^ p⁻¹ * D) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p) (volume.restrict s) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hb : Bornology.IsBounded s := hΩb.subset hsub
  let _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨ψ, hψ, _, h, k⟩ := hw.exists_smooth_approx_of_convex ENNReal.ofReal_ne_top hΩ hΩb hΩc
  have hm := Measure.restrict_mono_set volume hsub
  apply le_of_tendsto_of_tendsto (h.mono_measure hm).sub_average.tendsto_eLpNorm_self
    (ENNReal.Tendsto.const_mul (k.mono_measure hm).norm.tendsto_eLpNorm_self
      (Or.inr ENNReal.ofReal_ne_top))
  refine Eventually.of_forall fun n => ?_
  simp only [norm_gradient_eq_norm_fderiv]
  rw [eLpNorm_norm _ ((hψ n).continuous_fderiv (by simp)).aestronglyMeasurable]
  simpa only [finrank_euclideanSpace_fin] using
    ((hψ n).of_le (m := 1) (by simp)).eLpNorm_sub_average_le_of_convex volume hs hb hc hD₀ hD hp

/-- Convex subdomains of the unit ball. -/
theorem MemW1pWitness.eLpNorm_sub_average_le_of_convex {p : ℝ} (hp : 1 < p)
    {u : E → ℝ} (hw : MemW1pWitness (ENNReal.ofReal p) u (ball (0 : E) 1))
    {s : Set E} (hs : MeasurableSet s) (hc : Convex ℝ s)
    (hsub : s ⊆ ball (0 : E) 1) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    eLpNorm (fun x => u x - ⨍ y in s, u y) (ENNReal.ofReal p) (volume.restrict s) ≤
      ENNReal.ofReal (lineMapIntegralFactor d ^ p⁻¹ * D) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p) (volume.restrict s) := by
  exact hw.eLpNorm_sub_average_le_on_convex hp.le isOpen_ball isBounded_ball
    (convex_ball _ _) hs hc hsub hD₀ hD

/-- Scale-invariant weak Poincaré inequality on an arbitrary ball. -/
theorem MemW1pWitness.eLpNorm_sub_average_ball_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hw : MemW1pWitness p u (ball x₀ R)) :
    eLpNorm (fun x => u x - ⨍ y in ball x₀ R, u y) p (volume.restrict (ball x₀ R)) ≤
      ENNReal.ofReal (CPoincVal d * R) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) p (volume.restrict (ball x₀ R)) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 1 ≤ q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, by simpa using ENNReal.toReal_mono hp' hp, (ENNReal.ofReal_toReal hp').symm⟩
  have hd : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖x - y‖ ≤ 2 * R := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (mem_ball.mp (ball_subset_ball_two_mul_of_mem hy hx)).le
  refine (hw.eLpNorm_sub_average_le_on_convex hq isOpen_ball isBounded_ball
    (convex_ball _ _) measurableSet_ball (convex_ball _ _) Set.Subset.rfl (by positivity) hd).trans ?_
  rw [CPoincVal, mul_comm (2 : ℝ) (lineMapIntegralFactor d), mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (one_le_lineMapIntegralFactor d)
      (inv_le_one_of_one_le₀ hq)) (by positivity))) _

theorem MemW1pWitness.lpNorm_sub_average_ball_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hw : MemW1pWitness p u (ball x₀ R)) :
    lpNorm (fun x => u x - ⨍ y in ball x₀ R, u y) p (volume.restrict (ball x₀ R)) ≤
      CPoincVal d * R * lpNorm (fun x => ‖hw.weakGrad x‖) p (volume.restrict (ball x₀ R)) := by
  have hC := zero_le_one.trans (one_le_CPoincVal d)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.weakGrad_norm_memLp.eLpNorm_ne_top)
    (hw.eLpNorm_sub_average_ball_le hp hp' hR)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC hR.le), toReal_eLpNorm,
    toReal_eLpNorm] at h

/-- Unit-ball Poincare estimate packaged for direct reuse. -/
theorem poincare_unitBall_W1p_of_one_le
    {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (CPoincVal d) *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  simpa only [mul_one] using
    hw.eLpNorm_sub_average_ball_le hp' ENNReal.ofReal_ne_top zero_lt_one

/-- Unit-ball Poincare estimate packaged for direct reuse. -/
theorem poincare_unitBall_W1p_public
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (CPoincVal d) *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  exact poincare_unitBall_W1p_of_one_le hp.le hw

/-! ## Extension gradient `eLpNorm` bound -/

omit [NeZero d] in
/-- Convert the lintegral-level extension gradient bound into an `eLpNorm`
bound using Poincare. -/
private theorem extension_gradient_eLpNorm_bound
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hwv : MemW1pWitness (ENNReal.ofReal p) v (Metric.ball (0 : E) 1))
    {hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) v) Set.univ}
    (hgrad_bound :
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1,
              (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume) +
          CUnitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1,
                (ENNReal.ofReal |v x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1,
                (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume))
    (hv_poincare :
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
        ENNReal.ofReal (CPoincVal d) *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : E) 1))) :
    eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume ≤
    C_extensionGrad d p *
      eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B := Metric.ball (0 : E) 1
  let μ := volume.restrict B
  let pp := ENNReal.ofReal p
  let Cp := ENNReal.ofReal (CPoincVal d)
  let Ce := CUnitBallExtensionGrad d p
  let Gext := eLpNorm (fun x => ‖hwExt.weakGrad x‖) pp volume
  let Gv := eLpNorm (fun x => ‖hwv.weakGrad x‖) pp μ
  let Fv := eLpNorm v pp μ
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := le_of_lt hp
  have h_abs_eq : ∀ x, ENNReal.ofReal |v x| = ENNReal.ofReal ‖v x‖ :=
    fun x => by rw [Real.norm_eq_abs]
  have hpow : Gext ^ p ≤ Gv ^ p + Ce * (Fv ^ p + Gv ^ p) := by
    have hGext_eq : Gext ^ p = ∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume := by
      change eLpNorm (fun x => ‖hwExt.weakGrad x‖) pp volume ^ p = _
      have hGext_meas : AEStronglyMeasurable hwExt.weakGrad volume := by
        simpa only [Measure.restrict_univ] using hwExt.weakGrad_memLp.aestronglyMeasurable
      rw [eLpNorm_norm _ hGext_meas, ← lintegral_rpow_norm_eq_eLpNorm_pow hp0 hGext_meas]
    have hGv_eq : Gv ^ p = ∫⁻ x in B, (ENNReal.ofReal ‖hwv.weakGrad x‖) ^ p ∂volume := by
      change eLpNorm (fun x => ‖hwv.weakGrad x‖) pp μ ^ p = _
      rw [eLpNorm_norm _ hwv.weakGrad_memLp.aestronglyMeasurable,
        ← lintegral_rpow_norm_eq_eLpNorm_pow hp0 hwv.weakGrad_memLp.aestronglyMeasurable]
    have hFv_eq : Fv ^ p = ∫⁻ x in B, (ENNReal.ofReal |v x|) ^ p ∂volume := by
      change eLpNorm v pp μ ^ p = _
      have : (fun x => (ENNReal.ofReal ‖v x‖) ^ p) = (fun x => (ENNReal.ofReal |v x|) ^ p) :=
        funext fun x => by rw [Real.norm_eq_abs]
      rw [← lintegral_rpow_norm_eq_eLpNorm_pow hp0 hwv.memLp.aestronglyMeasurable, this]
    rw [hGext_eq, hGv_eq, hFv_eq]
    exact hgrad_bound
  have hFvp : Fv ^ p ≤ Cp ^ p * Gv ^ p :=
    calc Fv ^ p ≤ (Cp * Gv) ^ p :=
          ENNReal.rpow_le_rpow (show Fv ≤ Cp * Gv from hv_poincare) hp0.le
      _ = Cp ^ p * Gv ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
  have hpow2 : Gext ^ p ≤ (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := by
    calc Gext ^ p ≤ Gv ^ p + Ce * (Fv ^ p + Gv ^ p) := hpow
      _ ≤ Gv ^ p + Ce * (Cp ^ p * Gv ^ p + Gv ^ p) := by gcongr
      _ = (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := by ring
  have hCe1 : 1 ≤ Ce := by
    change 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1)
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) :=
            (ENNReal.one_le_ofReal).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (ENNReal.one_le_rpow (by norm_num : (1:ℝ≥0∞) ≤ 2) (by linarith : 0 < p - 1))
  have hK : 1 + Ce * (Cp ^ p + 1) ≤ (C_extensionGrad d p) ^ p := by
    change 1 + Ce * (Cp ^ p + 1) ≤ (1 + Ce * (Cp + 1)) ^ p
    have hCep : Ce ≤ Ce ^ p := by
      conv_lhs => rw [show Ce = Ce ^ (1 : ℝ) from (ENNReal.rpow_one Ce).symm]
      exact ENNReal.rpow_le_rpow_of_exponent_le hCe1 hp1
    have h_cp1 : Cp ^ p + 1 ≤ (Cp + 1) ^ p := by
      simpa [ENNReal.one_rpow] using ENNReal.add_rpow_le_rpow_add Cp 1 hp1
    have h_add : 1 + (Ce * (Cp + 1)) ^ p ≤ (1 + Ce * (Cp + 1)) ^ p := by
      simpa [ENNReal.one_rpow] using
        ENNReal.add_rpow_le_rpow_add 1 (Ce * (Cp + 1)) hp1
    calc 1 + Ce * (Cp ^ p + 1)
        ≤ 1 + Ce ^ p * (Cp + 1) ^ p := by gcongr
      _ = 1 + (Ce * (Cp + 1)) ^ p := by
          congr 1; exact (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
      _ ≤ (1 + Ce * (Cp + 1)) ^ p := h_add
  calc Gext ≤ C_extensionGrad d p * Gv :=
        (ENNReal.rpow_le_rpow_iff hp0).mp (calc
          Gext ^ p ≤ (1 + Ce * (Cp ^ p + 1)) * Gv ^ p := hpow2
          _ ≤ (C_extensionGrad d p) ^ p * Gv ^ p := by gcongr
          _ = (C_extensionGrad d p * Gv) ^ p :=
              (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm)

/-! ## Main theorem -/

/-- Sobolev-Poincare inequality on the unit ball. -/
theorem sobolev_poincare_unitBall
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
      (volume.restrict (Metric.ball (0 : E) 1)) ≤
    CSobolevPoincare d p *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  let B := Metric.ball (0 : E) 1
  let ubar := ⨍ y in B, u y ∂volume
  let v : E → ℝ := fun x => u x - ubar
  let pstar := ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))
  let hwv := memW1pWitnessSubConstUnitBall (d := d) hp hw ubar
  have hwv_grad : hwv.weakGrad = hw.weakGrad :=
    memW1pWitness_sub_const_unitBall_weakGrad hp hw ubar
  obtain ⟨hwExt, hcpt, hagree, _hfun_bound, hgrad_bound⟩ :=
    exists_unitBall_W1p_extension (d := d) hp hwv
  have hW01 : MemW01p (ENNReal.ofReal p) (unitBallExtension (d := d) v) Set.univ :=
    memW01p_of_memW1p_of_tsupport_subset isOpen_univ hp hwExt.memW1p hcpt
      (Set.subset_univ _)
  obtain ⟨hwSob, hSob⟩ := sobolev_of_memW01p_univ (d := d) (le_of_lt hp) hpd hW01
  have hae_grad : hwSob.weakGrad =ᵐ[volume] hwExt.weakGrad := by
    have h := MemW1pWitness.ae_eq_p (d := d) isOpen_univ (show 1 ≤ p from le_of_lt hp)
      hwSob hwExt
    simpa [Measure.restrict_univ] using h
  have hSob' :
      eLpNorm (unitBallExtension (d := d) v) pstar volume ≤
        ENNReal.ofReal (CGns d p) *
          eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := by
    calc
      eLpNorm (unitBallExtension (d := d) v) pstar volume
          ≤ ENNReal.ofReal (CGns d p) *
              eLpNorm (fun x => ‖hwSob.weakGrad x‖) (ENNReal.ofReal p) volume := hSob
      _ = ENNReal.ofReal (CGns d p) *
            eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := by
          congr 1
          exact eLpNorm_congr_ae (hae_grad.fun_comp (‖·‖))
  have hrestrict :
      eLpNorm v pstar (volume.restrict B) ≤
        eLpNorm (unitBallExtension (d := d) v) pstar volume := by
    calc
      eLpNorm v pstar (volume.restrict B)
          = eLpNorm (unitBallExtension (d := d) v) pstar (volume.restrict B) := by
            apply eLpNorm_congr_ae
            have : ∀ᵐ x ∂(volume.restrict B), v x = unitBallExtension (d := d) v x := by
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              exact (hagree x hx).symm
            exact this
      _ ≤ eLpNorm (unitBallExtension (d := d) v) pstar volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  have hv_poinc_raw :
      eLpNorm (fun x => u x - ⨍ y in B, u y ∂volume) (ENNReal.ofReal p)
        (volume.restrict B) ≤
      ENNReal.ofReal (CPoincVal d) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
          (volume.restrict B) :=
    poincare_unitBall_W1p_public (d := d) hp hw
  have hv_poinc :
      eLpNorm v (ENNReal.ofReal p) (volume.restrict B) ≤
        ENNReal.ofReal (CPoincVal d) *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
    rw [hwv_grad]
    exact hv_poinc_raw
  have hgrad_absorb :
      eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume ≤
        C_extensionGrad d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) :=
    extension_gradient_eLpNorm_bound (d := d) hp hwv hgrad_bound hv_poinc
  have hwv_grad_eq : (fun x => ‖hwv.weakGrad x‖) = (fun x => ‖hw.weakGrad x‖) := by
    ext x
    rw [hwv_grad]
  calc
    eLpNorm v pstar (volume.restrict B)
        ≤ eLpNorm (unitBallExtension (d := d) v) pstar volume := hrestrict
    _ ≤ ENNReal.ofReal (CGns d p) *
          eLpNorm (fun x => ‖hwExt.weakGrad x‖) (ENNReal.ofReal p) volume := hSob'
    _ ≤ ENNReal.ofReal (CGns d p) *
          (C_extensionGrad d p *
            eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
              (volume.restrict B)) := by
          gcongr
    _ = ENNReal.ofReal (CGns d p) * C_extensionGrad d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rw [mul_assoc]
    _ = CSobolevPoincare d p *
          eLpNorm (fun x => ‖hwv.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rfl
    _ = CSobolevPoincare d p *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict B) := by
          rw [hwv_grad_eq]

/-! ## Existential version -/

/-- Sobolev-Poincare inequality for `MemW1p` in existential form. -/
theorem sobolev_poincare_unitBall'
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ C : ℝ≥0∞, ∃ G : E → E,
      HasWeakGrad G u (Metric.ball (0 : E) 1) ∧
      eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
        (volume.restrict (Metric.ball (0 : E) 1)) ≤
      C * eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hfLp := hu.1
  choose gi hgi using hu.2
  let G : E → E := fun x => WithLp.toLp 2 (fun i => gi i x)
  let hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1) :=
    { memLp := hfLp
      weakGrad := G
      weakGrad_component_memLp := by
        intro i
        simpa [G, PiLp.toLp_apply] using (hgi i).1
      isWeakGrad := by
        intro i
        simpa [G, PiLp.toLp_apply] using (hgi i).2 }
  exact ⟨CSobolevPoincare d p, G, hw.isWeakGrad,
    sobolev_poincare_unitBall hp hpd hw⟩

/-! ## Smooth version -/

/-- A C¹ function restricted to any bounded open set has a canonical witness. -/
noncomputable def MemW1pWitness.ofContDiffBounded
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) : MemW1pWitness p u Ω where
  memLp := hu.continuous.memLp_of_isBounded hb _
  weakGrad := gradient u
  weakGrad_component_memLp i := by
    simp_rw [gradient_apply_eq_fderiv_single]
    exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_isBounded hb _
  isWeakGrad := by
    intro i
    simp_rw [gradient_apply_eq_fderiv_single]
    exact HasWeakPartialDeriv.of_contDiff hΩ hu

/-- Sobolev-Poincare for smooth functions on the unit ball. -/
theorem sobolev_poincare_smooth_unitBall
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
      (volume.restrict (Metric.ball (0 : E) 1)) ≤
    CSobolevPoincare d p *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have h := sobolev_poincare_unitBall (d := d) hp hpd
    (MemW1pWitness.ofContDiffBounded isOpen_ball isBounded_ball (hu.of_le (by simp)))
  simpa only [MemW1pWitness.ofContDiffBounded, norm_gradient_eq_norm_fderiv] using h

end DeGiorgi
