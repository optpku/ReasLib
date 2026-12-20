/-
Source: https://github.com/openai/math
-/

/- Adapted from the Gaussian moment identities for periodic and tail-space jets
in openai/math, revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-! # Moment identities from directional integration by parts -/

@[expose] public noncomputable section

open Filter MeasureTheory

namespace ReasLib

/-- Multiplication by a bounded continuous test function after translation and scaling
preserves integrability of a scalar kernel. -/
theorem integrable_mul_affine_comp {n : ℕ} {k f : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hk : Integrable k) (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C) (X : (Fin n → ℝ)) (s : ℝ) :
    Integrable (fun y => k y * f (X + s • y)) := by
  have hc := hf.comp ((continuous_const (y := X)).add (continuous_id.const_smul s))
  exact hk.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun y => hC (X + s • y))

/-- If the directional derivative of a density is the negative of a moment kernel,
integration against that kernel transfers the derivative to the test function. -/
theorem integral_moment_of_fderiv {n : ℕ} {k m u du : (Fin n → ℝ) → ℝ}
    {v : Fin n → ℝ} {s : ℝ} (hk : Differentiable ℝ k) (hu : Differentiable ℝ u)
    (hgrad : ∀ y, fderiv ℝ k y v = -m y) (htest : ∀ y, fderiv ℝ u y v = s * du y)
    (hm : Integrable fun y => m y * u y) (hn : Integrable fun y => k y * u y)
    (hd : Integrable fun y => k y * du y) :
    (∫ y, m y * u y) = s * ∫ y, k y * du y := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := k) (g := u) (v := v)
    (by simp only [hgrad, neg_mul]; exact hm.neg)
    (by simpa only [htest, mul_left_comm] using hd.const_mul s)
    hn (fun y _ => hk y) (fun y _ => hu y)
  simp only [hgrad, htest, neg_mul, integral_neg, neg_neg] at h
  rw [show (fun y => k y * (s * du y)) = (fun y => s * (k y * du y)) by
    funext y; ring, integral_const_mul] at h
  exact h.symm

end ReasLib
