/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.EntireOrder
public import ReasLib.Analysis.Complex.HarmonicMajorant
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic

/-!
# Growth of a nonvanishing entire factor

For a normalized entire function G, Jensen gives a nonnegative average
of log ‖G‖ on every circle of radius at least one. Upper bounds for G
and H G therefore control log ‖H‖ by harmonic majorization. The proof
is valid on circles through zeros of G and needs no minimum modulus
estimate.
-/

public section
open Real Complex Set Metric Filter InnerProductSpace Function.locallyFinsuppWithin

namespace Complex

variable {H G : ℂ → ℂ} {R : ℝ}

theorem circleAverage_log_norm_nonneg (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    (hR : 1 ≤ R) : 0 ≤ circleAverage (fun z ↦ Real.log ‖G z‖) 0 R := by
  have h := logCounting_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (hG.differentiableOn.analyticOnNhd isOpen_univ)) hR
  rw [logCounting_divisor_eq_circleAverage_sub_const
    (fun z ↦ (hG.analyticAt z).meromorphicAt) (by linarith),
    (hG.analyticAt _).meromorphicTrailingCoeffAt_of_ne_zero (by simp [h₀]),
    h₀, norm_one, Real.log_one, sub_zero] at h
  exact h

/-- Upper bounds for a product and its normalized second factor control
the first factor in the half disk whenever it is zero-free. -/
theorem log_norm_le_of_mul_le_on_sphere (hH : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0)
    (hG : Differentiable ℂ G) (h₀ : G 0 = 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : 1 ≤ R) (hp : ∀ u ∈ sphere (0 : ℂ) R, ‖H u * G u‖ ≤ Real.exp A)
    (hg : ∀ u ∈ sphere (0 : ℂ) R, ‖G u‖ ≤ Real.exp B)
    {z : ℂ} (hz : 2 * ‖z‖ ≤ R) : Real.log ‖H z‖ ≤ 3 * (A + B) := by
  have hr : 0 < R := by linarith
  have hb : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have han : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  have hd : HarmonicOnNhd (fun u ↦ Real.log ‖H u‖) (closedBall 0 R) :=
    fun u _ ↦ (hH.analyticAt u).harmonicAt_log_norm (hne u)
  have hi : CircleIntegrable (fun u ↦ Real.log ‖G u‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun u _ ↦ (hG.analyticAt u).meromorphicAt)
  let g := (fun _ : ℂ ↦ A + B) - (fun u ↦ Real.log ‖G u‖)
  have hav : circleAverage g 0 R ≤ A + B := by
    unfold g
    rw [circleAverage_sub (circleIntegrable_const _ _ _) hi,
      circleAverage_const]
    exact sub_le_self _ (circleAverage_log_norm_nonneg hG h₀ hR)
  have hk : (R + ‖z - 0‖) / (R - ‖z - 0‖) ≤ 3 := by
    rw [sub_zero, div_le_iff₀ (by linarith : 0 < R - ‖z‖)]
    linarith
  have he : ∀ᶠ u in codiscreteWithin (sphere (0 : ℂ) R),
      Real.log ‖H u‖ ≤ g u ∧ 0 ≤ g u := by
    have hf := codiscreteWithin_le_codiscrete_inf_principal (sphere (0 : ℂ) R)
    filter_upwards [(hf.trans inf_le_right) (mem_principal_self _),
      (hf.trans inf_le_left) (han.preimage_zero_mem_codiscrete (by simp [h₀] : G 0 ≠ 0))]
      with u hu hgu
    have hg' : G u ≠ 0 := hgu
    have hp' := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (mul_ne_zero (hne u) hg'))).mpr (hp u hu)
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne u)) (norm_ne_zero_iff.mpr hg')] at hp'
    have hbu := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hg')).mpr (hg u hu)
    simp only [g, Pi.sub_apply]
    constructor <;> linarith
  have Hle := hd.le_mul_circleAverage_of_majorant hb ((circleIntegrable_const _ _ _).sub hi) he
  refine Hle.trans ?_
  have hK : 0 ≤ (R + ‖z - 0‖) / (R - ‖z - 0‖) := by
    rw [sub_zero]
    exact div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_left hav hK).trans
    (mul_le_mul_of_nonneg_right hk (by positivity))

/-- Growth of a nonvanishing factor at the same real exponent as the
two input bounds. The product estimate is needed only outside the unit disk. -/
theorem norm_le_exp_rpow_of_mul {ρ A B : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0)
    (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    (hp : ∀ u, 1 ≤ ‖u‖ → ‖H u * G u‖ ≤ Real.exp (A * (1 + ‖u‖) ^ ρ))
    (hg : ∀ u, ‖G u‖ ≤ Real.exp (B * (1 + ‖u‖) ^ ρ)) (z : ℂ) :
    ‖H z‖ ≤ Real.exp (3 * (A + B) * 3 ^ ρ * (1 + ‖z‖) ^ ρ) := by
  let R := 2 * (1 + ‖z‖)
  have hr : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  have hur {u : ℂ} (hu : u ∈ sphere (0 : ℂ) R) : ‖u‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using hu
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (hne z))]
  refine (log_norm_le_of_mul_le_on_sphere (A := A * (1 + R) ^ ρ) (B := B * (1 + R) ^ ρ)
    hH hne hG h₀ (by positivity) (by positivity) hr ?_ ?_ (by unfold R; linarith)).trans ?_
  · intro u hu
    simpa only [hur hu] using hp u ((hur hu).symm ▸ hr)
  · intro u hu
    simpa only [hur hu] using hg u
  · rw [← add_mul, ← mul_assoc, mul_assoc (3 * (A + B)), ← Real.mul_rpow
      (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
    gcongr
    unfold R
    linarith [norm_nonneg z]

theorem Hadamard.EntireOfOrderAtMost.of_mul {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hp : Hadamard.EntireOfOrderAtMost ρ (H * G))
    (hg : Hadamard.EntireOfOrderAtMost ρ G)
    (hd : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0) (h₀ : G 0 = 1) :
    Hadamard.EntireOfOrderAtMost ρ H := by
  refine ⟨hd, fun ε hε ↦ ?_⟩
  obtain ⟨A, hA, ha⟩ := hp.exists_bound hε
  obtain ⟨B, hB, hb⟩ := hg.exists_bound hε
  exact ⟨3 * (A + B) * 3 ^ (ρ + ε), by positivity,
    norm_le_exp_rpow_of_mul (by positivity) hA.le hB.le hd hne hg.1 h₀ (fun u _ ↦ ha u) hb⟩

end Complex
