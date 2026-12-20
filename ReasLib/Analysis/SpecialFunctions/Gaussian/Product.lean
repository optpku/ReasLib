/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Gaussian.Normalization
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Products of Gaussian measures

Use the same integral identity for Euclidean spaces, products and arbitrary
finite families. Neither the Radon measure nor the quadratic form needs to
be inferred from a type.
-/

public section

open Real Fintype

namespace MeasureTheory.IsGaussianVolume

theorem realSq : IsGaussianVolume (volume : Measure ℝ) (1 / 2) (· ^ 2) := by
  simpa only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs] using norm_sq ℝ

theorem complexSq : IsGaussianVolume (volume : Measure ℂ) 1 (‖·‖ ^ 2) := by
  have hv := norm_sq ℂ
  norm_num [Complex.finrank_real_complex] at hv
  exact hv

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {μ : Measure V} {ν : Measure W} {q : V → ℝ} {r : W → ℝ} {a b : ℝ}

theorem lintegral_enorm_exp_neg_pi (h : IsGaussianVolume μ a q) :
    ∫⁻ x, ‖Real.exp (-π * q x)‖ₑ ∂μ = 1 := by
  simpa only [Real.enorm_eq_ofReal_abs, abs_of_pos (exp_pos _), div_self pi_pos.ne',
    Real.one_rpow, ENNReal.ofReal_one] using h.lintegral_exp_eq pi_pos

theorem prod [SFinite μ] [SFinite ν] (h : IsGaussianVolume μ a q) (k : IsGaussianVolume ν b r) :
    IsGaussianVolume (μ.prod ν) (a + b) (fun x ↦ q x.1 + r x.2) := by
  constructor
  intro t ht
  rw [rpow_add (by positivity), ← h.integral_exp_eq ht, ← k.integral_exp_eq ht,
    ← integral_prod_mul]
  simp only [mul_add, Real.exp_add]

/-- Independent factors may have different dimensions and underlying measures. -/
theorem pi_of_forall {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)]
    {d : ι → ℝ} {Q : ∀ i, X i → ℝ} (h : ∀ i, IsGaussianVolume (m i) (d i) (Q i)) :
    IsGaussianVolume (Measure.pi m) (∑ i, d i) (fun x ↦ ∑ i, Q i (x i)) := by
  constructor
  intro t ht
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (-t * Q i x)), Real.rpow_sum_of_pos (by positivity)]
  exact Finset.prod_congr rfl (fun i _ => (h i).integral_exp_eq ht)

/-- The product identity expressed using canonical volume in both factors. -/
theorem prod_volume {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] {Q : X → ℝ} {R : Y → ℝ}
    (h : IsGaussianVolume volume a Q) (k : IsGaussianVolume volume b R) :
    IsGaussianVolume volume (a + b) (fun x : X × Y ↦ Q x.1 + R x.2) :=
  h.prod k

theorem pi {X ι : Type*} [MeasureSpace X] [Fintype ι] [SigmaFinite (volume : Measure X)]
    {Q : X → ℝ} (h : IsGaussianVolume volume a Q) :
    IsGaussianVolume volume (a * card ι) (fun x : ι → X ↦ ∑ i, Q (x i)) := by
  simpa [mul_comm] using! pi_of_forall (fun _ : ι ↦ h)

end MeasureTheory.IsGaussianVolume
