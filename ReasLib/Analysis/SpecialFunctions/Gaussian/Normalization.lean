/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Gaussian normalization

The same normalization works with a coordinate volume, a Haar measure on a
real vector space, and the volume of an inner product space. The quadratic
function and measure are explicit, so no choice of coordinates is required.
-/

public section

open Real Set Filter
open scoped ENNReal

namespace MeasureTheory

/-- Gaussian integrals relative to a measure, with exponent equal to half the
real dimension in the Euclidean case. -/
structure IsGaussianVolume {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (a : ℝ) (q : V → ℝ) : Prop where
  integral_exp_eq : ∀ {t : ℝ}, 0 < t → ∫ x, exp (-t * q x) ∂μ = (π / t) ^ a

namespace IsGaussianVolume

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  {μ : Measure V} {ν : Measure W} {a t : ℝ} {q : V → ℝ}

/-- A Euclidean space with its canonical volume is Gaussian-normalized. -/
theorem norm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsGaussianVolume (volume : Measure E) (Module.finrank ℝ E / 2 : ℝ) (‖·‖ ^ 2) :=
  ⟨fun ht => GaussianFourier.integral_rexp_neg_mul_sq_norm ht⟩

/-- The value determines integrability even without separate measurability hypotheses. -/
theorem integrable (h : IsGaussianVolume μ a q) (ht : 0 < t) :
    Integrable (fun x => exp (-t * q x)) μ :=
  .of_integral_ne_zero ((h.integral_exp_eq ht).trans_ne (by positivity))

theorem lintegral_exp_eq (h : IsGaussianVolume μ a q) (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (exp (-t * q x)) ∂μ = ENNReal.ofReal ((π / t) ^ a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable ht)
    (Eventually.of_forall fun _ => (exp_pos _).le), h.integral_exp_eq ht]

/-- The normalized Gaussian is a probability density. -/
theorem integral_normalized (h : IsGaussianVolume μ a q) (ht : 0 < t) :
    ∫ x, ((π / t) ^ a)⁻¹ * exp (-t * q x) ∂μ = 1 := by
  rw [integral_const_mul, h.integral_exp_eq ht, inv_mul_cancel₀ (by positivity)]

theorem lintegral_normalized (h : IsGaussianVolume μ a q) (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (((π / t) ^ a)⁻¹ * exp (-t * q x)) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((h.integrable ht).const_mul _)
    (Eventually.of_forall fun _ => by positivity), h.integral_normalized ht, ENNReal.ofReal_one]

/-- Invariance under a measure-preserving change of variables. -/
theorem comp {e : W → V} (h : IsGaussianVolume μ a q) (he : MeasurePreserving e ν μ)
    (hm : MeasurableEmbedding e) : IsGaussianVolume ν a (q ∘ e) := by
  constructor
  intro t ht
  exact (he.integral_comp hm (fun x => exp (-t * q x))).trans (h.integral_exp_eq ht)

/-- The form of the normalization used by the heat kernel. -/
theorem integral_exp_div_four_mul (h : IsGaussianVolume μ a q) (ht : 0 < t) :
    ∫ x, exp (-q x / (4 * t)) ∂μ = (4 * π * t) ^ a := by
  rw [show 4 * π * t = π / (4 * t)⁻¹ by rw [div_inv_eq_mul]; ring,
    ← h.integral_exp_eq (by positivity : 0 < (4 * t)⁻¹)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [div_eq_inv_mul, mul_neg, neg_mul]

/-- The unit-mass Gaussian test at scale π suffices to compare normalizations,
even when the two exponents are presented differently. -/
theorem measurePreserving [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [BorelSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [BorelSpace W]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {b : ℝ} {r : W → ℝ}
    (h : IsGaussianVolume μ a q) (k : IsGaussianVolume ν b r)
    (e : V ≃ₗ[ℝ] W) (he : ∀ x, r (e x) = q x) : MeasurePreserving e μ ν := by
  let := e.finiteDimensional
  let : LocallyCompactSpace W := .of_finiteDimensional_of_complete ℝ W
  let : SecondCountableTopology W :=
    (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv.toHomeomorph.isInducing.secondCountableTopology
  have m : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  refine ⟨m.measurable, addHaar_eq_of_integral_eq_one (f := fun x => exp (-π * r x)) ?_ ?_⟩
  · simpa only [div_self pi_pos.ne', Real.one_rpow] using k.integral_exp_eq pi_pos
  · rw [m.integral_map]
    simpa only [he, div_self pi_pos.ne', Real.one_rpow] using h.integral_exp_eq pi_pos

end IsGaussianVolume

end MeasureTheory
