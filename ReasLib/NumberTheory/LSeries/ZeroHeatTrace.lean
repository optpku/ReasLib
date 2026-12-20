/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.LaplaceTransform.Resolvent
import ReasLib.NumberTheory.LSeries.ExplicitFormula.Heat
import ReasLib.NumberTheory.LSeries.ZeroHeatSemigroup

/-!
# A heat trace criterion for the critical line

On the critical line the Gaussian explicit formula is the heat trace of
the squared ordinates. Conversely, even a one-sided comparison almost
everywhere in positive time suffices. The Laplace weight exp(−t/4)
takes the two expansions to the symmetric partial fractions at one
and to the height sum, in the opposite order to the height bound.
-/

noncomputable section

open Complex MeasureTheory LaplaceTransform Set
open scoped InnerProductSpace

namespace riemannZeta

/-- The arithmetic Laplace transform. Its defining expression only
contains primes, the Gaussian kernel and the archimedean term. -/
def heatResolvent (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, cexp (-s * t) * heatExpression t

theorem heatResolvent_ofReal (s : ℝ) :
    heatResolvent s = ((∫ t : ℝ in Ioi 0, Real.exp (-s * t) * heatExpression t : ℝ) : ℂ) := by
  have he (t : ℝ) : cexp (-(s : ℂ) * t) * heatExpression t =
      ((Real.exp (-s * t) * heatExpression t : ℝ) : ℂ) := by push_cast; rfl
  simp only [heatResolvent, he]
  exact integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ ↦ Real.exp (-s * t) * heatExpression t)

/-- Laplace transform on the entire half-plane supplied by the height
bound. The formula includes nonreal parameters. -/
theorem resolvent_heatExpression {s : ℂ} (hs : -(169 / 4) < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) * heatExpression t) (Ioi 0) ∧
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℂ) / (s - ((ρ : ℂ) - 1/2) ^ 2))
      (heatResolvent s) := by
  unfold heatResolvent
  simp only [sub_eq_add_neg s]
  apply integral_exp_series
  · intro ρ
    rw [add_re, neg_re]
    exact sub_pos.mpr (ρ.centered_sq_re_lt.trans hs) |>.trans_eq (sub_eq_add_neg ..)
  · have hn (ρ : NontrivialZero) : ‖(order ρ : ℂ)‖ = (order ρ : ℝ) := by
      rw [← ofReal_intCast, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ρ.one_le_order)]
    simp_rw [hn]
    apply summable_order_div_of_sq_im_le_add (C := 1/4 - s.re)
    intro ρ
    have hp := mul_pos ρ.strip.1 (sub_pos.mpr ρ.strip.2)
    simp [sq]
    nlinarith
  intro t ht
  refine (hasSum_heatExpression ht).congr_fun fun ρ ↦ ?_
  rw [neg_neg, mul_comm (t : ℂ)]

/-- The same half-plane is available for the diagonal heat semigroup. -/
theorem resolvent_zeroHeatTrace {s : ℝ} (hs : -(169 / 4) < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * zeroHeatTrace t) (Ioi 0) ∧
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℝ) / (s + (ρ : ℂ).im ^ 2))
      (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * zeroHeatTrace t) := by
  have h := integral_exp_series_real (s := s) (F := zeroHeatTrace)
    (m := fun ρ : NontrivialZero ↦ (order ρ : ℝ))
    (z := fun ρ ↦ (((ρ : ℂ).im ^ 2 : ℝ) : ℂ))
    (fun ρ ↦ zero_le_one.trans ρ.one_le_order)
    (fun ρ ↦ by rw [ofReal_re]; nlinarith [ρ.abs_im_gt, sq_abs (ρ : ℂ).im])
    (summable_order_div_of_sq_im_le_add (C := -s) fun ρ ↦ by rw [ofReal_re]; linarith)
    (fun t ht ↦ by simpa only [ofReal_mul, ofReal_exp, ofReal_neg] using
        Complex.hasSum_ofReal.mpr (hasSum_zeroHeatTrace ht))
  refine ⟨h.1, Complex.hasSum_ofReal.mp ?_⟩
  simpa only [ofReal_div, ofReal_add] using h.2

theorem integrableOn_exp_heatExpression {s : ℝ} (hs : -(169 / 4) < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * heatExpression t) (Ioi 0) := by
  have h := (resolvent_heatExpression (s := s) hs).1
  have he (t : ℝ) : cexp (-(s : ℂ) * t) * heatExpression t =
      ((Real.exp (-s * t) * heatExpression t : ℝ) : ℂ) := by push_cast; rfl
  simp only [he] at h
  exact h.re

/-- The integrated prime and Gamma terms evaluate to the total mass
of the symmetric partial fractions. -/
theorem integral_heatExpression :
    (∫ t : ℝ in Ioi 0, Real.exp (-(1/4) * t) * heatExpression t) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  apply Complex.ofReal_injective
  rw [← heatResolvent_ofReal]
  apply (resolvent_heatExpression (by norm_num)).2.unique
  refine hasSum_order_div_mul_one_sub_eval.congr_fun fun ρ ↦ ?_
  push_cast
  ring

end riemannZeta

open riemannZeta

theorem RiemannHypothesis.zeroHeatTrace_eq (h : RiemannHypothesis) {t : ℝ} (ht : 0 < t) :
    zeroHeatTrace t = heatExpression t := by
  apply (hasSum_zeroHeatTrace ht).unique
  apply Complex.hasSum_ofReal.mp
  refine (hasSum_heatExpression ht).congr_fun fun ρ ↦ ?_
  have he : (ρ : ℂ) - 1/2 = (ρ : ℂ).im * I := by
    apply Complex.ext <;> simp [riemannHypothesis_iff_riemannXi.mp h ρ ρ.property]
  rw [he, mul_pow, I_sq]
  push_cast
  ring_nf

/-- The one-sided criterion only compares values almost everywhere. -/
theorem riemannHypothesis_iff_ae_zeroHeatTrace_le :
    RiemannHypothesis ↔ ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), zeroHeatTrace t ≤ heatExpression t := by
  constructor
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (h.zeroHeatTrace_eq ht).le
  intro h
  apply riemannHypothesis_iff_tsum_height.mpr
  refine le_antisymm ?_ le_tsum_height
  have h₁ := resolvent_zeroHeatTrace (s := 1/4) (by norm_num)
  rw [h₁.2.tsum_eq, ← integral_heatExpression]
  apply integral_mono_ae h₁.1 (integrableOn_exp_heatExpression (by norm_num))
  filter_upwards [h] with t ht using mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

theorem riemannHypothesis_iff_zeroHeatTrace :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → zeroHeatTrace t = heatExpression t := by
  refine ⟨fun h _ ht ↦ h.zeroHeatTrace_eq ht, fun h ↦ riemannHypothesis_iff_ae_zeroHeatTrace_le.mpr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (h t ht).le

/-- In any fixed orthonormal basis, the diagonal of the heat semigroup
sums to the explicit prime expression exactly under RH. -/
theorem riemannHypothesis_iff_heatTrace {κ : Type*} (d : HilbertBasis κ ℝ ZeroSpace) :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t →
      HasSum (fun i ↦ ⟪d i, zeroHeatSemigroup t (d i)⟫_ℝ) (heatExpression t) := by
  rw [riemannHypothesis_iff_zeroHeatTrace]
  exact forall_congr' fun _ ↦ forall_congr' fun ht ↦
    ⟨fun he ↦ he ▸ hasSum_diagonal_zeroHeatSemigroup d ht,
      (hasSum_diagonal_zeroHeatSemigroup d ht).unique⟩
