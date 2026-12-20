/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Gaussian.Normalization
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Euclidean heat kernel

Dilation of the normalised Gaussian gives the same unit mass in every
finite dimension. The closed formula identifies the constants in its
Fourier and Laplace transforms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Gaussian

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V]

omit [Nontrivial V] in
theorem gauss_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
  exact (IsGaussianVolume.norm_sq V).integrable ha

theorem gaussMoment_int (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => ‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r : ℝ => r ^ k * Real.exp (-a * r ^ 2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((Module.finrank ℝ V - 1 + k : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa only [smul_eq_mul, Real.rpow_natCast, pow_add, mul_assoc] using h

def baseHeatMass (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    : ℝ :=
  (Real.pi / (4 : ℝ)⁻¹) ^ (Module.finrank ℝ V / 2 : ℝ)

def baseHeat (x : V) : ℝ :=
  (baseHeatMass V)⁻¹ * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseHeatMass_pos : 0 < baseHeatMass V := by
  unfold baseHeatMass
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem baseHeat_nonneg (x : V) : 0 ≤ baseHeat x := by
  exact mul_nonneg (inv_nonneg.mpr (baseHeatMass_pos (V := V)).le)
    (Real.exp_pos _).le

omit [Nontrivial V] in
theorem baseHeat_int : Integrable (baseHeat : V → ℝ) := by
  unfold baseHeat
  exact (gauss_integrable (V := V) (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul _

omit [Nontrivial V] in
theorem integral_baseHeat : ∫ x : V, baseHeat x = 1 := by
  exact (IsGaussianVolume.norm_sq V).integral_normalized (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)

def heatScale (t : ℝ) : ℝ := Real.sqrt t

def heatKernel (t : ℝ) (x : V) : ℝ :=
  ((heatScale t) ^ Module.finrank ℝ V)⁻¹ *
    baseHeat ((heatScale t)⁻¹ • x)

theorem heatScale_pos {t : ℝ} (ht : 0 < t) : 0 < heatScale t := by
  simpa [heatScale] using Real.sqrt_pos.2 ht

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : V) :
    0 ≤ heatKernel t x := by
  unfold heatKernel
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (heatScale_pos ht).le _))
    (baseHeat_nonneg _)

omit [Nontrivial V] in
theorem heatKernel_int {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t : V → ℝ) := by
  unfold heatKernel
  exact (baseHeat_int (V := V)).comp_smul (inv_ne_zero (heatScale_pos ht).ne') |>.const_mul _

omit [Nontrivial V] in
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : V, heatKernel t x = 1 := by
  let r := heatScale t
  have hr : 0 < r := heatScale_pos ht
  unfold heatKernel
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) baseHeat hr.le,
    integral_baseHeat]
  simp only [smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ hr.ne')

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem heatKernel_eq {t : ℝ} (ht : 0 < t) (x : V) :
    heatKernel t x =
      (4 * π * t) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [neg_div, Real.rpow_neg (by positivity)]
  have hscale : (heatScale t) ^ Module.finrank ℝ V = t ^ (Module.finrank ℝ V / 2 : ℝ) := by
    rw [heatScale, sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
    ring_nf
  unfold heatKernel baseHeat baseHeatMass
  rw [hscale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, heatScale, sq_sqrt ht.le,
    ← mul_assoc, ← mul_inv, ← Real.mul_rpow ht.le (by positivity)]
  ring_nf

theorem heatKernel_real {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x = (√(4 * π * t))⁻¹ * Real.exp (-x^2 / (4*t)) := by
  simp [heatKernel_eq ht, neg_div, Real.rpow_neg (by positivity : 0 ≤ 4 * π * t), Real.sqrt_eq_rpow]

end Gaussian
