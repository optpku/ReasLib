/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ZetaGrowth
import ReasLib.NumberTheory.LSeries.LogDerivRegion
import ReasLib.NumberTheory.LSeries.ZetaLogDerivative
import ReasLib.NumberTheory.LSeries.ZetaLogDirichletSeries
import Architect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The classical zero-free region

The same expansion on a moving disc gives the lower bound on the
horizontal distance of a zero from `re s = 1` and the subsequent uniform
bound on the logarithmic derivative. The argument uses the nonnegative
trigonometric polynomial `3 + 4 cos θ + cos (2 θ)` only through the general
inequality for Dirichlet series with nonnegative coefficients.
-/

open Complex Set

namespace riemannZeta

local notation "ζ" => riemannZeta

private lemma three_four_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ 3 * -(logDeriv ζ (1 + δ)).re + 4 * -(logDeriv ζ (1 + δ + I * t)).re +
      -(logDeriv ζ (1 + δ + 2 * I * t)).re := by
  have h := LSeries.three_four_one_nonneg (σ := 1 + δ) (t := t)
    (a := ArithmeticFunction.vonMangoldt) (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    ArithmeticFunction.map_zero
    (ArithmeticFunction.hasSum_vonMangoldt_div_cpow (by simp [hδ]))
    (ArithmeticFunction.hasSum_vonMangoldt_div_cpow (by simp [hδ]))
    (ArithmeticFunction.hasSum_vonMangoldt_div_cpow (by simp [hδ]))
  simpa only [ofReal_add, ofReal_one, neg_div, neg_re, logDeriv_apply] using h

/-- An upper bound for the negative real part on the right of one, with a
separate estimate retaining the contribution of any zero at height `t`. -/
private theorem exists_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 2 ≤ |t| →
      -(logDeriv ζ (1 + δ + I * t)).re ≤ C * Real.log |t| ∧
      ∀ ρ : ℂ, ζ ρ = 0 → ρ.im = t →
        -(logDeriv ζ (1 + δ + I * t)).re ≤ C * Real.log |t| - 1 / (1 + δ - ρ.re) := by
  obtain ⟨C, hp, he⟩ := exists_disc_bounds (u := 2/3) (r := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C + 7, by positivity, ?_⟩
  intro δ hδ t ht
  let z : ℂ := 1 + δ + I * t
  have hzr : z.re = 1 + δ := by simp [z]
  have hz : ‖z - (3/2 + I * t)‖ ≤ 2/3 := by
    rw [show z - (3/2 + I * t) = ((δ - 1/2 : ℝ) : ℂ) by simp [z]; ring,
      norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hδ.1, hδ.2]
  have hn : ζ z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith [hδ.1])
  have hh := (he t ht).2 z hz hn
  have hsum := (Complex.re_le_norm _).trans ((norm_neg _).trans_le hh)
  let F (a : ℂ) := ((analyticOrderNatAt ζ a : ℂ) / (z - a)).re
  have hmain : -(logDeriv ζ z).re + ∑ a ∈ zeroesNear t (3/4), F a ≤ C * Real.log |t| := by
    rw [Complex.neg_re, Complex.sub_re, Complex.re_sum, neg_sub, sub_eq_neg_add] at hsum
    exact hsum
  have hpos (a : ℂ) (ha : a ∈ zeroesNear t (3/4)) : 0 ≤ F a := by
    have hlt := re_lt_one_of_zero (mem_zeroesNear.mp ha).1
    simp only [F, div_re, natCast_re, sub_re, natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [hδ.1])) (normSq_nonneg _)
  have hplain := (le_add_of_nonneg_right (Finset.sum_nonneg hpos)).trans hmain
  have hlog := (Real.log_two_gt_d9.trans_le (Real.log_le_log zero_lt_two ht))
  refine ⟨hplain.trans (by rw [add_mul]; linarith), ?_⟩
  intro ρ hρ him
  have hlt := re_lt_one_of_zero hρ
  by_cases hmem : 3/4 ≤ ρ.re
  · have hin : ρ ∈ zeroesNear t (3/4) := by
      rw [mem_zeroesNear]
      refine ⟨hρ, ?_⟩
      rw [show ρ - (3/2 + I * t) = ((ρ.re - 3/2 : ℝ) : ℂ) by apply Complex.ext <;> simp [him],
        norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hterm : 1 / (1 + δ - ρ.re) ≤ F ρ := by
      have hd : z - ρ = ((1 + δ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [z, him]
      unfold F
      rw [hd, ← ofReal_natCast, ← ofReal_div, ofReal_re]
      exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_analyticOrderAt_toNat_of_zero hρ)
        (by linarith [hδ.1])
    have hs := (add_le_add le_rfl (hterm.trans (Finset.single_le_sum hpos hin))).trans hmain
    rw [add_mul]
    change -(logDeriv ζ z).re ≤ _
    linarith
  · have hsmall : 1 / (1 + δ - ρ.re) ≤ 4 := by
      rw [div_le_iff₀ (by linarith [hδ.1])]
      linarith [hδ.1]
    rw [add_mul]
    change -(logDeriv ζ z).re ≤ _
    linarith

/-- A zero at height `|t| ≥ 2` stays a distance at least `E / log |t|` from
the line `re s = 1`. -/
@[blueprint "ZeroInequality"
  (title := "Classical zero-free region")
  (statement := /-- For some $E>0$ every zero $\rho=\sigma+it$ with $|t|\ge2$
    satisfies $\sigma\le1-E/\log|t|$. -/)
  (proof := /-- Combine the real part of the Dirichlet series at heights
    $0,t,2t$ using the nonnegative polynomial $3+4\cos\theta+\cos(2\theta)$.
    Keep the contribution from $\rho$ at height $t$ and use
    \ref{LogDerivZetaFinalBound} on both moving discs. -/)]
theorem exists_zero_free_constant :
    ∃ E ∈ Ioo (0 : ℝ) (1/14), ∀ ρ : ℂ, ζ ρ = 0 → 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - E / Real.log |ρ.im| := by
  obtain ⟨A, hA, ha⟩ :=
    exists_logDeriv_le_inv_add
  obtain ⟨C, hC, hc⟩ := exists_shift_bound
  let D := 5 * (A + 1) + 6 * C
  have hD : 1 < D := by dsimp [D]; linarith
  have hD₀ := zero_lt_one.trans hD
  refine ⟨(14 * D)⁻¹, ⟨by positivity, ?_⟩, ?_⟩
  · rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
    linarith
  intro ρ hρ ht
  let t := ρ.im
  let L := Real.log |t|
  have hlog : 0.69 < L := by
    have := Real.log_two_gt_d9.trans_le (Real.log_le_log zero_lt_two ht)
    dsimp [L, t]; linarith
  have hL : 0 < L := by linarith
  let δ := 1 / (2 * D * L)
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by unfold δ; positivity, (div_lt_one (by positivity)).mpr ?_⟩
    nlinarith
  have h₀ : -(logDeriv ζ (1 + δ)).re ≤ 1 / δ + A := by
    rw [← neg_re]
    exact (Complex.re_le_norm _).trans (by
      simpa [one_div] using ha (1 + δ) (by simp [hδ.1]))
  have h₁ := (hc δ hδ t ht).2 ρ hρ rfl
  have ht₂ : 2 ≤ |2 * t| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have h₂ : -(logDeriv ζ (1 + δ + 2 * I * t)).re ≤ C * (2 * L) := by
    have h := (hc δ hδ _ ht₂).1
    rw [ofReal_mul, ofReal_ofNat, ← mul_assoc, mul_comm I, abs_mul, abs_of_pos zero_lt_two,
      Real.log_mul (by norm_num) (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by unfold L; linarith [Real.log_le_log zero_lt_two ht]) hC.le)
  have hδinv : 1 / δ = 2 * D * L := one_div_one_div _
  have h₃ : 3 * A + 6 * C * L ≤ D * L := by
    unfold D
    nlinarith
  have hdist : 0 < 1 + δ - ρ.re := by linarith [hδ.1, re_lt_one_of_zero hρ]
  have hbound : 4 / (1 + δ - ρ.re) ≤ 7 * D * L := by
    change -(logDeriv ζ (1 + δ + I * t)).re ≤ C * L - 1 / (1 + δ - ρ.re) at h₁
    rw [div_eq_mul_one_div 4]
    linarith only [h₀, h₁, h₂, h₃, hδinv, three_four_one hδ.1 t]
  have hgap' : 4 / (7 * D * L) ≤ 1 + δ - ρ.re := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hdist).mp hbound
  have hconversion : 4 / (7 * D * L) = δ + (14 * D)⁻¹ / L := by
    unfold δ
    field_simp
    ring
  change ρ.re ≤ 1 - (14 * D)⁻¹ / L
  linarith


/-- A nearby zero has comparable height. It therefore satisfies a
zero-free estimate at the original height with half the width. -/
private lemma local_gap {E : ℝ} (hE : 0 < E)
    (hfree : ∀ a : ℂ, ζ a = 0 → 2 ≤ |a.im| → a.re ≤ 1 - E / Real.log |a.im|)
    {t : ℝ} (ht : 3 ≤ |t|) {a : ℂ} (ha : a ∈ zeroesNear t (3/4)) :
    a.re ≤ 1 - E / (2 * Real.log |t|) := by
  obtain ⟨h₀, hr⟩ := mem_zeroesNear.mp ha
  have hd : |a.im - t| ≤ 3/4 := by simpa using (abs_im_le_norm _).trans hr
  have ham : 2 ≤ |a.im| := by
    linarith [abs_sub_abs_le_abs_sub t a.im, abs_sub_comm t a.im]
  refine (hfree a h₀ ham).trans (sub_le_sub_left ?_ _)
  apply div_le_div_of_nonneg_left hE.le (Real.log_pos (by linarith))
  rw [show 2 * Real.log |t| = Real.log (|t| ^ 2) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by linarith)
  nlinarith [abs_sub_abs_le_abs_sub a.im t]

/-- On the right of a comparison line at distance `A / L` from the pole,
absolute convergence bounds the logarithmic derivative by `O(L)`. -/
private theorem right_bound {D A L : ℝ} (hD : 0 ≤ D)
    (hb : ∀ s : ℂ, 1 < s.re → ‖logDeriv ζ s‖ ≤ (s.re - 1)⁻¹ + D)
    (hA : 0 < A) (hL : 1 ≤ L) {s : ℂ} (hs : 1 + A / L ≤ s.re) :
    ‖logDeriv ζ s‖ ≤ (A⁻¹ + D) * L := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < A / L := by positivity
  refine (hb s (by linarith)).trans ?_
  rw [add_mul, inv_mul_eq_div]
  have hi : (s.re - 1)⁻¹ ≤ (A / L)⁻¹ := (inv_le_inv₀ (by linarith) hp).mpr (by linarith)
  rw [inv_div] at hi
  exact add_le_add hi (le_mul_of_one_le_right hD hL)

/-- A single logarithm suffices throughout a fixed fraction of the
zero-free region, including the endpoint `|im s| = 3`. -/
@[blueprint "LogDerivZetaUniformLogBound"
  (title := "A uniform bound in the zero-free region")
  (statement := /-- There exist $A,C>0$ such that for $|t|\ge 3$ and
    $\sigma\ge1-A/\log|t|$, the function $\zeta$ is nonzero and
    $|\zeta'/\zeta(\sigma+it)|\le C\log|t|$. -/)
  (proof := /-- Compare the expansions in \ref{LogDerivZetaFinalBound}
    at the same height, using the line $1+A/\log|t|$ as the right endpoint.
    By \ref{ZeroInequality}, every nearby zero is farther to the left than
    the length of the displacement. Each principal part changes by at most
    its real part at the right endpoint. Absolute convergence bounds that
    endpoint and the rest of the right half-plane. -/)]
theorem exists_zero_free_region :
    ∃ A ∈ Ioc (0 : ℝ) (1/2), ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 3 ≤ |z.im| →
      1 - A / Real.log |z.im| ≤ z.re →
        ζ z ≠ 0 ∧ ‖logDeriv ζ z‖ ≤ C * Real.log |z.im| := by
  obtain ⟨E, ⟨hE, hE'⟩, hfree⟩ := exists_zero_free_constant
  obtain ⟨C, hC, he⟩ := exists_disc_bounds (u := 2/3) (r := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hb⟩ := exists_logDeriv_le_inv_add
  let A := E / 8
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, ⟨hA, by unfold A; linarith⟩, 3 * C + 2 * (A⁻¹ + D), by positivity, ?_⟩
  intro z ht hz
  let L := Real.log |z.im|
  have hlog : 1 ≤ L := (Real.one_lt_log_of_three_le ht).le
  have hL : 0 < L := zero_lt_one.trans_le hlog
  let δ := A / L
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 6 := (div_le_self hA.le hlog).trans (by unfold A; linarith)
  have hne : ζ z ≠ 0 := by
    intro h
    have hlt : A / L < E / L := div_lt_div_of_pos_right (by unfold A; linarith) hL
    linarith [hfree z h (by linarith)]
  refine ⟨hne, ?_⟩
  rcases le_total (1 + δ) z.re with hright | hleft
  · refine (right_bound hD hb hA hlog hright).trans (mul_le_mul_of_nonneg_right ?_ hL.le)
    linarith [inv_pos.mpr hA]
  let w : ℂ := 1 + (δ : ℂ) + I * z.im
  have hw : w.re = 1 + δ := by simp [w]
  have hwz : ‖w - z‖ = w.re - z.re := by
    rw [show w - z = ((w.re - z.re : ℝ) : ℂ) by apply Complex.ext <;> simp [w],
      norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hg (a : ℂ) (ha : a ∈ zeroesNear z.im (3/4)) : ‖w - z‖ < z.re - a.re := by
    have h := local_gap hE hfree ht ha
    rw [show E / (2 * Real.log |z.im|) = 4 * δ by
      unfold δ A L; ring] at h
    change 1 - δ ≤ z.re at hz
    linarith
  have hcenter (s : ℂ) (him : s.im = z.im) (hs : s.re ∈ Set.Icc (1 - δ) (1 + δ)) :
      ‖s - (3/2 + I * z.im)‖ ≤ 2/3 := by
    rw [show s - (3/2 + I * z.im) = ((s.re - 3/2 : ℝ) : ℂ)
      by apply Complex.ext <;> simp [him], norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have herr := (he z.im (by linarith)).2
  have hu := herr z (hcenter z rfl ⟨hz, hleft⟩) hne
  have hv := herr w (hcenter w (by simp [w]) ⟨by linarith, hw.le⟩)
    (riemannZeta_ne_zero_of_one_lt_re (by linarith))
  have h := Disc.norm_le_of_principal_parts (analyticOrderNatAt ζ) hwz hg hu hv
  refine h.trans ?_
  linarith [right_bound hD hb hA hlog hw.ge]

/-- All four bounds hold on one half-strip, with no upper restriction on
the real part. The strip width and constant are uniform in the height. -/
@[blueprint "ZetaUniformBounds"
  (title := "Two-sided logarithmic bounds in the zero-free region")
  (statement := /-- For $|t| \ge 3$ and $\sigma \ge 1-A/\log |t|$, one has
    $|\zeta| + |1/\zeta| + |\zeta'/\zeta| \ll \log |t|$ and
    $|\zeta'| \ll \log^2 |t|$. -/)
  (proof := /-- Apply the interval Grönwall inequality to ζ in both
    directions, starting at $1+1/(C\log |t|)$, where the Euler product
    bounds both ζ and its inverse. Use \ref{LogDerivZetaUniformLogBound}
    on the horizontal segment. -/)]
theorem exists_uniform_bounds :
    ∃ A ∈ Ioc (0 : ℝ) (1/2), ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 3 ≤ |z.im| →
      1 - A / Real.log |z.im| ≤ z.re →
        ζ z ≠ 0 ∧ max ‖ζ z‖ ‖(ζ z)⁻¹‖ ≤ B * Real.log |z.im| ∧
        ‖logDeriv ζ z‖ ≤ B * Real.log |z.im| ∧ ‖deriv ζ z‖ ≤ B * Real.log |z.im| ^ 2 := by
  obtain ⟨A, hA, C, hC, hb⟩ := exists_zero_free_region
  let D := (1 + C) * Real.exp (1 + C * A)
  have hD : 0 < D := by unfold D; positivity
  let B := max (max D C) (C * D)
  have hBD : D ≤ B := le_trans (le_max_left ..) (le_max_left ..)
  have hBC : C ≤ B := le_trans (le_max_right ..) (le_max_left ..)
  refine ⟨A, hA, B, hD.trans_le hBD, fun z ht hz ↦ ?_⟩
  let L := Real.log |z.im|
  have hl : 1 ≤ L := (Real.one_lt_log_of_three_le ht).le
  have hp := zero_lt_one.trans_le hl
  have hi : z.im ≠ 0 := by rintro he; norm_num [he] at ht
  obtain ⟨hn, hd⟩ := hb z ht hz
  have hbound : max ‖ζ z‖ ‖(ζ z)⁻¹‖ ≤ D * L := by
    have h₀ := hA.1
    refine (max_norm_inv_le_of_logDeriv_le hi (K := C * L) (by positivity)
      (d := A / L) (by positivity) hz ?_).trans ?_
    · intro w hw hzw
      simpa only [hw] using hb w (hw.symm ▸ ht) (by rw [hw]; exact hz.trans hzw)
    rw [show C * L * (A / L) = C * A by field_simp]
    unfold D
    rw [mul_right_comm (1 + C), add_mul 1 C L, one_mul L]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨hn, hbound.trans (mul_le_mul_of_nonneg_right hBD hp.le),
    hd.trans (mul_le_mul_of_nonneg_right hBC hp.le), ?_⟩
  rw [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)] at hd
  calc
    _ ≤ C * L * (D * L) := hd.trans
      (mul_le_mul_of_nonneg_left (le_trans (le_max_left ..) hbound) (by positivity))
    _ = C * D * L ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

open Asymptotics Filter in
/-- Uniform estimates on any family entering the classical region, including
paths whose real part approaches one from below as the height tends to infinity. -/
theorem isBigO_of_tendsto_abs_im_atTop :
    ∃ A ∈ Ioc (0 : ℝ) (1 / 2), ∀ {ι : Type*} {l : Filter ι} {z : ι → ℂ},
      Tendsto (fun i ↦ |(z i).im|) l atTop →
      (∀ᶠ i in l, 1 - A / Real.log |(z i).im| ≤ (z i).re) →
      ((fun i ↦ ζ (z i)) =O[l] fun i ↦ Real.log |(z i).im|) ∧
      ((fun i ↦ (ζ (z i))⁻¹) =O[l] fun i ↦ Real.log |(z i).im|) ∧
      ((fun i ↦ logDeriv ζ (z i)) =O[l] fun i ↦ Real.log |(z i).im|) ∧
      ((fun i ↦ deriv ζ (z i)) =O[l] fun i ↦ Real.log |(z i).im| ^ 2) := by
  obtain ⟨A, hA, B, _, hb⟩ := exists_uniform_bounds
  refine ⟨A, hA, fun {ι l z} ht hz ↦ ?_⟩
  have he := (ht.eventually (eventually_ge_atTop 3)).and hz
  refine ⟨isBigO_iff.mpr ⟨B, ?_⟩, isBigO_iff.mpr ⟨B, ?_⟩,
    isBigO_iff.mpr ⟨B, ?_⟩, isBigO_iff.mpr ⟨B, ?_⟩⟩
  all_goals
    filter_upwards [he] with i hi
    obtain ⟨_, hv, hd, hd'⟩ := hb (z i) hi.1 hi.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.one_lt_log_of_three_le hi.1; positivity)]
  · exact (le_max_left ..).trans hv
  · exact (le_max_right ..).trans hv
  · exact hd
  · exact hd'

end riemannZeta

/-- Accommodate the bounded heights by reducing the width once. -/
theorem riemannZeta.exists_classical_logDerivRegion :
    ∃ A : ℝ, LogDerivRegion A 1 1 := by
  obtain ⟨A, hA, C, hC, h⟩ := exists_zero_free_region
  obtain ⟨σ, hσ, hs⟩ := exists_zero_free_box 3
  let B := min A (1 - σ)
  refine ⟨B, ⟨⟨lt_min hA.1 (sub_pos.mpr hσ), (min_le_left ..).trans hA.2⟩,
    zero_le_one, le_rfl, ?_, C, hC, ?_⟩⟩
  · intro z ht hz
    exact hs z ht (by linarith [show B ≤ 1 - σ from min_le_right ..])
  · intro z ht hz
    rw [Real.rpow_one] at hz
    rw [Real.rpow_one]
    exact h z ht (le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (show B ≤ A from min_le_left ..) (Real.log_nonneg (by linarith))) _) hz)

/-- A classical zero-free parameter is available without a critical-line hypothesis. -/
theorem riemannZeta.exists_classicalZeroFree : ∃ R > 0, classicalZeroFree R := by
  obtain ⟨A, hA⟩ := exists_classical_logDerivRegion
  exact ⟨A⁻¹, inv_pos.mpr hA.width.1, hA.classicalZeroFree⟩
