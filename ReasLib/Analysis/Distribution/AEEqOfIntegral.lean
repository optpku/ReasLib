/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness from tests on open sets -/

public section

open MeasureTheory Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {U : Set E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Smooth tests supported inside an open set distinguish locally integrable
Banach-valued functions up to almost-everywhere equality there. -/
theorem IsOpen.ae_eq_restrict_of_integral_contDiff_smul_eq (hU : IsOpen U)
    {f g : E → F} (hf : LocallyIntegrableOn f U μ) (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x • f x ∂μ) = ∫ x, φ x • g x ∂μ) :
    f =ᵐ[μ.restrict U] g := by
  have hz : ∀ᵐ x ∂μ, x ∈ U → (f - g) x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    intro φ hd hc hs
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hf.integrable_smul_left_of_hasCompactSupport hd.continuous hc hs)
      (hg.integrable_smul_left_of_hasCompactSupport hd.continuous hc hs), h φ hd hc hs, sub_self]
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mpr hz] with x hx
  exact sub_eq_zero.mp hx

/-- The scalar version uses the restricted integral occurring in the weak
derivative and divergence equations. -/
theorem IsOpen.ae_eq_restrict_of_setIntegral_contDiff_mul_eq (hU : IsOpen U)
    {f g : E → ℝ} (hf : LocallyIntegrableOn f U μ) (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * φ x ∂μ) = ∫ x in U, g x * φ x ∂μ) :
    f =ᵐ[μ.restrict U] g := by
  refine hU.ae_eq_restrict_of_integral_contDiff_smul_eq hf hg ?_
  intro φ hd hc hs
  have he (u : E → ℝ) : (∫ x in U, u x * φ x ∂μ) = ∫ x, φ x • u x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
    simp only [smul_eq_mul, mul_comm]
  rw [← he, ← he, h φ hd hc hs]
