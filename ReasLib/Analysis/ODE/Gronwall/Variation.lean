/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization under Apache 2.0.
Source: lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/VariationBounds.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

module

public import Mathlib.Analysis.ODE.Gronwall

/-! # Grönwall estimates for first and second variations -/

@[expose] public section

namespace ODE

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous Grönwall estimate with initial norm bounded by `C`. -/
theorem first_variation_bound_mul {J J' : ℝ → E} {K C t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn J (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt J (J' s) s)
    (h₀ : ‖J 0‖ ≤ C) (hb : ∀ s ∈ Ico 0 t, ‖J' s‖ ≤ K * ‖J s‖) :
    ‖J t‖ ≤ C * Real.exp (K * t) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0) hc
    (fun s hs => (hd s hs).hasDerivWithinAt) h₀
    (fun s hs => by simpa only [add_zero] using hb s hs) t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero] using h

/-- The homogeneous Grönwall estimate for initial norm at most one. -/
theorem first_variation_bound {J J' : ℝ → E} {K t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn J (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt J (J' s) s)
    (h₀ : ‖J 0‖ ≤ 1) (hb : ∀ s ∈ Ico 0 t, ‖J' s‖ ≤ K * ‖J s‖) :
    ‖J t‖ ≤ Real.exp (K * t) := by
  simpa only [one_mul] using first_variation_bound_mul ht hc hd h₀ hb

private theorem second_variation_gronwall_estimate {B B' : ℝ → E} {K C t : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : ContinuousOn B (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt B (B' s) s)
    (h₀ : B 0 = 0)
    (hb : ∀ s ∈ Ico 0 t,
      ‖B' s‖ ≤ K * ‖B s‖ + C * K * Real.exp (2 * K * s)) :
    ‖B t‖ ≤ C * Real.exp (2 * K * t) * (Real.exp (K * t) - 1) := by
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖B' s‖ ≤ K * ‖B s‖ + C * K * Real.exp (2 * K * t) := by
    apply (hb s hs).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hK.le)
    apply Real.exp_le_exp.mpr
    nlinarith [hs.2.le]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := K) (ε := C * K * Real.exp (2 * K * t)) hc
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (show ‖B 0‖ ≤ 0 by simp [h₀]) hbound t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h
  dsimp only at h
  simp only [sub_zero, zero_mul, zero_add] at h
  have hcancel : (C * K * Real.exp (2 * K * t)) / K = C * Real.exp (2 * K * t) := by
    field_simp [hK.ne']
  rw [hcancel] at h
  exact h

/-- Bound a second variation driven by an exponentially growing forcing term. -/
theorem second_variation_bound_mul {B B' : ℝ → E} {K C t : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : ContinuousOn B (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt B (B' s) s)
    (h₀ : B 0 = 0)
    (hb : ∀ s ∈ Ico 0 t,
      ‖B' s‖ ≤ K * ‖B s‖ + C * K * Real.exp (2 * K * s)) :
    ‖B t‖ ≤ C * (Real.exp (4 * K * t) - Real.exp (2 * K * t)) := by
  have h := second_variation_gronwall_estimate hK hC ht hc hd h₀ hb
  have heq : Real.exp (2 * K * t) * (Real.exp (K * t) - 1) =
      Real.exp (3 * K * t) - Real.exp (2 * K * t) := by
    have he : 2 * K * t + K * t = 3 * K * t := by ring
    rw [mul_sub, ← Real.exp_add, mul_one, he]
  rw [mul_assoc, heq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The second-variation estimate with unit forcing coefficient. -/
theorem second_variation_bound {B B' : ℝ → E} {K t : ℝ}
    (hK : 0 < K) (ht : 0 ≤ t) (hc : ContinuousOn B (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt B (B' s) s)
    (h₀ : B 0 = 0)
    (hb : ∀ s ∈ Ico 0 t,
      ‖B' s‖ ≤ K * ‖B s‖ + K * Real.exp (2 * K * s)) :
    ‖B t‖ ≤ Real.exp (4 * K * t) - Real.exp (2 * K * t) := by
  simpa only [one_mul] using second_variation_bound_mul (C := 1) hK
    (by norm_num) ht hc hd h₀ (by simpa only [one_mul] using hb)

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/SecondVariationSharp.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
/-- A tangent-line bound for the exponential increment. -/
theorem exp_sub_one_le_mul_exp (r : ℝ) :
    Real.exp r - 1 ≤ r * Real.exp r := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

/-- A perturbation bound starting from zero, including a vanishing coefficient. -/
theorem gronwallBound_zero_le_mul_exp {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (x : ℝ) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rcases hK.eq_or_lt with rfl | h
  · simp [gronwallBound]
  simp only [gronwallBound_of_K_ne_0 h.ne', zero_mul, zero_add]
  calc
    _ ≤ ε / K * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _) (div_nonneg hε h.le)
    _ = _ := by field_simp

/-- The second variation bound retaining its vanishing time factor. -/
theorem second_variation_bound_sharp_mul
    {B B' : ℝ → E} {K C t : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : ContinuousOn B (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt B (B' s) s) (h₀ : B 0 = 0)
    (hb : ∀ s ∈ Ico 0 t,
      ‖B' s‖ ≤ K * ‖B s‖ + C * K * Real.exp (2 * K * s)) :
    ‖B t‖ ≤ C * K * t * Real.exp (3 * K * t) := by
  calc
    ‖B t‖ ≤ C * Real.exp (2 * K * t) * (Real.exp (K * t) - 1) :=
      second_variation_gronwall_estimate hK hC ht hc hd h₀ hb
    _ ≤ C * Real.exp (2 * K * t) * (K * t * Real.exp (K * t)) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _)
        (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * K * t * (Real.exp (2 * K * t) * Real.exp (K * t)) := by ring
    _ = C * K * t * Real.exp (3 * K * t) := by
      rw [← Real.exp_add]
      congr 2
      ring

end ODE
