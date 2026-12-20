/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import Mathlib.Analysis.Complex.AbsMax
import ReasLib.Analysis.Meromorphic.Factorization
import ReasLib.Analysis.Complex.Disc.Reflection
import ReasLib.Analysis.Meromorphic.FiniteZeros

/-!
# Reflecting the zeros of an analytic function

Cancel a finite set of zeros before multiplying by the reflected factors.
The boundary norm stays unchanged, while each cancelled zero increases the
norm at the centre by a known factor. Both the zero count and the estimate
for the logarithmic derivative use this same factorization.
-/

open ComplexConjugate Filter Metric Set Topology

namespace Complex.Disc

variable {f b : ℂ → ℂ} {r R B : ℝ} {s : Finset ℂ}

/-- The zeros in a closed disc, with the boundary included. -/
def zeroSet (r : ℝ) (f : ℂ → ℂ) : Set ℂ := {z | ‖z‖ ≤ r ∧ f z = 0}

theorem finite_zeroSet (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hR : 0 ≤ R) (hr : r ≤ R) (h₀ : f 0 ≠ 0) : (zeroSet r f).Finite := by
  simpa only [zeroSet, mem_closedBall, dist_zero_right] using
    hf.finite_zeroes_of_isCompact (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self hR) h₀ (isCompact_closedBall _ _) (closedBall_subset_closedBall hr)

/-- Clearing denominators keeps the Blaschke identity valid even at a zero.
The local identity also controls derivatives at points of the boundary. -/
structure IsBlaschkeTransform (f b : ℂ → ℂ) (s : Finset ℂ) (r R : ℝ) : Prop where
  zeros : ∀ a, a ∈ s ↔ a ∈ zeroSet r f
  analytic : AnalyticOnNhd ℂ b (closedBall 0 R)
  nonzero : ∀ w ∈ closedBall (0 : ℂ) r, b w ≠ 0
  identity : ∀ z ∈ closedBall (0 : ℂ) R,
    (fun w ↦ b w * ∏ a ∈ s, (w - a) ^ analyticOrderNatAt f a) =ᶠ[𝓝 z]
      fun w ↦ f w * ∏ a ∈ s, reflected R a w ^ analyticOrderNatAt f a

/-- Reflect precisely the zeros in the closed inner disc, with multiplicity. -/
theorem exists_blaschkeTransform (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₀ : f 0 ≠ 0)
    (hs : ∀ a, a ∈ s ↔ a ∈ zeroSet r f) : ∃ b, IsBlaschkeTransform f b s r R := by
  have hR := hr.trans hrR
  have ha (a : ℂ) (ha : a ∈ s) : ‖a‖ < R := ((hs a).mp ha).1.trans_lt hrR
  have hsR (a : ℂ) (h : a ∈ s) : a ∈ closedBall (0 : ℂ) R := by simpa using (ha a h).le
  have hfin (a : ℂ) (h : a ∈ s) : analyticOrderAt f a ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self hR.le) (hsR a h)
      (by rw [analyticOrderAt_eq_zero.mpr (.inr h₀)]; simp)
  obtain ⟨g, hg, hg₀, heq⟩ := hf.exists_factor_finset s hsR hfin
  let b := fun w ↦ g w * ∏ a ∈ s, reflected R a w ^ analyticOrderNatAt f a
  refine ⟨b, hs, ?_, ?_, ?_⟩
  · exact hg.mul (s.analyticOnNhd_fun_prod fun a _ _ _ ↦
      (analyticAt_const.sub ((analyticAt_id.mul analyticAt_const).div_const)).pow _)
  · intro w hw
    have hw' : ‖w‖ ≤ r := by simpa using hw
    apply mul_ne_zero
    · by_cases h : w ∈ s
      · exact hg₀ _ h
      intro hgw
      have hwf : f w = 0 := by
        rw [(heq w (closedBall_subset_closedBall hrR.le hw)).eq_of_nhds, hgw, zero_mul]
      exact h ((hs w).mpr ⟨hw', hwf⟩)
    · exact Finset.prod_ne_zero_iff.mpr fun a h ↦
        pow_ne_zero _ (reflected_ne_zero (ha a h) (hw'.trans hrR.le))
  · intro z hz
    filter_upwards [heq z hz] with w hw
    exact (mul_right_comm (g w) _ _).trans (congrArg (· * _) hw.symm)

namespace IsBlaschkeTransform

theorem norm_le (h : IsBlaschkeTransform f b s r R) (hr : 0 < r) (hrR : r < R)
    (hb : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖b z‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := closedBall (0 : ℂ) R)
    isBounded_closedBall (DifferentiableOn.diffContOnCl (by
      rw [closure_closedBall]
      exact h.analytic.differentiableOn)) _ (subset_closure hz)
  rw [frontier_closedBall']
  intro w hw
  have hwR : ‖w‖ = R := by simpa using hw
  have heq := congrArg norm (h.identity w (sphere_subset_closedBall hw)).eq_of_nhds
  simp only [norm_mul, norm_prod, norm_pow, norm_reflected_on_sphere (hr.trans hrR) hwR] at heq
  have hn : ∏ a ∈ s, ‖w - a‖ ^ analyticOrderNatAt f a ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    apply pow_ne_zero
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e ↦
      (not_le.mpr hrR) (hwR ▸ e.symm ▸ ((h.zeros a).mp ha).1))
  exact (mul_right_cancel₀ hn heq).trans_le (hb w hwR)

/-- At the centre every reflected factor contributes `R / ‖a‖`. -/
theorem norm_zero (h : IsBlaschkeTransform f b s r R) (hR : 0 < R) (h₀ : f 0 ≠ 0) :
    ‖b 0‖ = ‖f 0‖ * ∏ a ∈ s, (R / ‖a‖) ^ analyticOrderNatAt f a := by
  have heq := congrArg norm (h.identity 0 (mem_closedBall_self hR.le)).eq_of_nhds
  simp only [norm_mul, norm_prod, norm_pow, reflected, zero_mul, zero_div, sub_zero,
    zero_sub, norm_neg, norm_real, Real.norm_of_nonneg hR.le] at heq
  have hn : ∏ a ∈ s, ‖a‖ ^ analyticOrderNatAt f a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _
      (norm_ne_zero_iff.mpr fun e ↦ h₀ (e ▸ ((h.zeros a).mp ha).2))
  simp only [div_pow, Finset.prod_div_distrib, ← mul_div_assoc]
  exact (eq_div_iff hn).mpr heq

theorem pow_sum_le (h : IsBlaschkeTransform f b s r R) (hr : 0 < r) (hrR : r < R)
    (h₀ : f 0 ≠ 0) :
    ‖f 0‖ * (R / r) ^ (∑ a ∈ s, analyticOrderNatAt f a) ≤ ‖b 0‖ := by
  have hR := hr.trans hrR
  rw [h.norm_zero hR h₀, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ ↦ by positivity) ?_) (norm_nonneg _)
  intro a ha
  have h' := (h.zeros a).mp ha
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hR.le (norm_pos_iff.mpr fun e ↦ h₀ ((congrArg f e).symm.trans h'.2)) h'.1) _

/-- The gain at the centre reduces the remaining relative growth by
at least one factor R/r per zero, with multiplicity. -/
theorem growth (h : IsBlaschkeTransform f b s r R) (hr : 0 < r) (hrR : r < R)
    (h₀ : f 0 ≠ 0) (hb : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B * ‖f 0‖) :
    (R / r) ^ (∑ a ∈ s, analyticOrderNatAt f a) ≤ B ∧
    ∀ z ∈ ball (0 : ℂ) r,
      ‖b z‖ ≤ B / (R / r) ^ (∑ a ∈ s, analyticOrderNatAt f a) * ‖b 0‖ := by
  have hR := hr.trans hrR
  have hp := h.pow_sum_le hr hrR h₀
  have hpow := hp.trans (h.norm_le hr hrR hb (mem_closedBall_self hR.le))
  rw [mul_comm B, mul_le_mul_iff_right₀ (norm_pos_iff.mpr h₀)] at hpow
  have hB := (by positivity : 0 ≤ (R / r) ^ (∑ a ∈ s, analyticOrderNatAt f a)).trans hpow
  refine ⟨hpow, fun z hz ↦ (h.norm_le hr hrR hb
    (closedBall_subset_closedBall hrR.le (ball_subset_closedBall hz))).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hB

/-- Jensen's bound with arbitrary outer radius and arbitrary nonzero value at
the centre. Only the boundary needs a norm bound. -/
@[blueprint "ZerosBound"
  (title := "Counting zeros with multiplicity")
  (statement := /-- If $f(0)\ne 0$ and $|f|\le B |f(0)|$ on $|z|=R$, then
    $\sum_{|a|\le r} m_f(a)\le \log B/\log(R/r)$ for $0<r<R$. -/)
  (proof := /-- Reflect the zeros in the inner disc and apply the maximum
    modulus principle to the resulting analytic function. -/)]
theorem sum_orders_le (h : IsBlaschkeTransform f b s r R) (hr : 0 < r) (hrR : r < R)
    (h₀ : f 0 ≠ 0) (hb : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B * ‖f 0‖) :
    (∑ a ∈ s, analyticOrderNatAt f a : ℕ) ≤ Real.log B / Real.log (R / r) := by
  have hpow := (h.growth hr hrR h₀ hb).1
  rw [le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hrR)), ← Real.log_pow]
  exact Real.log_le_log (by have := hr.trans hrR; positivity) hpow

end IsBlaschkeTransform

end Complex.Disc
