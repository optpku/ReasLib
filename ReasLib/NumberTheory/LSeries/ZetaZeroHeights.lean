/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.ZetaZeroSums
import ReasLib.Topology.Algebra.InfiniteSum.Reciprocal

/-!
# A height sum for the nontrivial zeros

The real part of the symmetric partial fractions at one has total mass
`2 + γ - log(4π)`. Comparing a single summand with its value on the
critical line gives a lower bound on the sum involving only heights and
multiplicities. Equality characterizes the Riemann hypothesis.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace riemannZeta

/-- Real part of the contribution of a point, with all its copies. -/
private def mass (ρ : NontrivialZero) : ℝ :=
  ((order ρ : ℂ) / ((ρ : ℂ) * (1 - ρ))).re

private theorem mass_eq (ρ : NontrivialZero) :
    let x := (ρ : ℂ).re
    let t := (ρ : ℂ).im
    mass ρ = (order ρ : ℝ) * (x * (1 - x) + t ^ 2) /
      ((x ^ 2 + t ^ 2) * ((1 - x) ^ 2 + t ^ 2)) := by
  rw [mass, Complex.div_re, normSq_mul]
  simp only [normSq_apply, mul_re,
    sub_re, sub_im, one_re, one_im, intCast_re, intCast_im, zero_mul, zero_div, add_zero]
  ring

/-- The symmetric partial fractions at one, evaluated in real constants. -/
theorem hasSum_order_div_mul_one_sub_eval :
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℂ) / ((ρ : ℂ) * (1 - ρ)))
      ((2 + eulerMascheroniConstant - Real.log (4 * π) : ℝ) : ℂ) := by
  have he := hasSum_order_div_mul_one_sub
  rw [completedRiemannZeta₀_zero_eq_one, completedRiemannZeta₀_one] at he
  rw [ofReal_sub, ofReal_log (by positivity)]
  push_cast
  convert he using 1
  ring

private theorem hasSum_mass :
    HasSum mass (2 + eulerMascheroniConstant - Real.log (4 * π)) :=
  Complex.hasSum_re hasSum_order_div_mul_one_sub_eval

private theorem lower (ρ : NontrivialZero) :
    (order ρ : ℝ) / (1 + (ρ : ℂ).im ^ 2) ≤ mass ρ := by
  rw [mass_eq]
  let x := (ρ : ℂ).re
  let t := (ρ : ℂ).im
  have hx : 0 < x := ρ.strip.1
  have hy : 0 < 1 - x := sub_pos.mpr ρ.strip.2
  have hu : 0 < x * (1 - x) := mul_pos hx hy
  have hv : 0 ≤ 1 - x * (1 - x) := by nlinarith [sq_nonneg (x - 1 / 2)]
  change (order ρ : ℝ) / (1 + t ^ 2) ≤ (order ρ : ℝ) * (x * (1 - x) + t ^ 2) /
    ((x ^ 2 + t ^ 2) * ((1 - x) ^ 2 + t ^ 2))
  rw [mul_div_assoc, ← mul_one_div (order ρ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans ρ.one_le_order)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hu.le (add_nonneg hv (by positivity : 0 ≤ 3 * t ^ 2))]

private theorem mass_nonneg (ρ : NontrivialZero) : 0 ≤ mass ρ :=
  le_trans (div_nonneg (zero_le_one.trans ρ.one_le_order) (by positivity)) (lower ρ)

/-- A bound on the total multiplicity in any finite collection of
nontrivial zeros of bounded height. -/
theorem sum_order_lt_of_abs_im_le (S : Finset NontrivialZero) {T : ℝ}
    (hT : ∀ ρ ∈ S, |(ρ : ℂ).im| ≤ T) :
    ∑ ρ ∈ S, (order ρ : ℝ) < 0.0462 * (1 + T ^ 2) := by
  have hs : ∑ ρ ∈ S, mass ρ < 0.0462 := by
    refine (hasSum_mass.summable.sum_le_tsum S fun ρ _ ↦ mass_nonneg ρ).trans_lt ?_
    rw [hasSum_mass.tsum_eq]
    exact zeroMass_bounds.2
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hs (by positivity : 0 < 1 + T ^ 2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hT ρ hρ) 2
  rw [sq_abs] at hsq
  exact ((div_le_iff₀ (by positivity)).mp (lower ρ)).trans
    (mul_le_mul_of_nonneg_left (by gcongr) (mass_nonneg ρ))

/-- If a set contains no conjugate pair, we can count all the reflected
points in the complementary half-plane as well. -/
theorem sum_order_lt_of_conjugate_notMem (S : Finset NontrivialZero) {T : ℝ}
    (hT : ∀ ρ ∈ S, |(ρ : ℂ).im| ≤ T)
    (hc : ∀ ρ ∈ S, NontrivialZero.conjugate ρ ∉ S) :
    ∑ ρ ∈ S, (order ρ : ℝ) < 0.0231 * (1 + T ^ 2) := by
  classical
  have hd : Disjoint S (S.image NontrivialZero.conjugate) := by
    refine Finset.disjoint_left.mpr fun ρ hρ h ↦ ?_
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact hc σ hσ hρ
  have h := sum_order_lt_of_abs_im_le (S ∪ S.image NontrivialZero.conjugate) (T := T) (by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with hx | hx
    · exact hT ρ hx
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
    simpa using hT σ hσ)
  have hi : Function.Involutive NontrivialZero.conjugate :=
    NontrivialZero.conjugate_conjugate
  rw [Finset.sum_union hd, Finset.sum_image hi.injective.injOn] at h
  simp only [NontrivialZero.order_conjugate] at h
  linarith

namespace NontrivialZero

theorem im_ne_zero (ρ : NontrivialZero) : (ρ : ℂ).im ≠ 0 := by
  intro he
  have h := sum_order_lt_of_abs_im_le {ρ} (T := 0) (by simp [he])
  rw [Finset.sum_singleton] at h
  linarith [ρ.one_le_order]

theorem conjugate_ne (ρ : NontrivialZero) : ρ.conjugate ≠ ρ := by
  intro he
  have h := congrArg (fun z : NontrivialZero ↦ (z : ℂ).im) he
  simp only [coe_conjugate, conj_im] at h
  exact ρ.im_ne_zero (by linarith)

theorem order_lt_height (ρ : NontrivialZero) :
    (order ρ : ℝ) < 0.0231 * (1 + (ρ : ℂ).im ^ 2) := by
  have h := sum_order_lt_of_conjugate_notMem {ρ} (T := |(ρ : ℂ).im|) (by simp)
    (by simpa using ρ.conjugate_ne)
  rwa [Finset.sum_singleton, sq_abs] at h

theorem abs_im_gt (ρ : NontrivialZero) : 13 / 2 < |(ρ : ℂ).im| := by
  nlinarith [ρ.one_le_order, ρ.order_lt_height, sq_abs (ρ : ℂ).im, abs_nonneg (ρ : ℂ).im]

/-- Below this height a second copy of the same zero, or a distinct
reflection in the critical line, would exceed the total mass. -/
theorem simple_and_critical_of_abs_im_le (ρ : NontrivialZero)
    (h : |(ρ : ℂ).im| ≤ 37 / 4) : order ρ = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  classical
  have ht : 0.0231 * (1 + (ρ : ℂ).im ^ 2) < 2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs (ρ : ℂ).im]
  have ho : order ρ < 2 := by exact_mod_cast ρ.order_lt_height.trans ht
  refine ⟨by have := one_le_order_of_zero ρ.zero; omega, ?_⟩
  by_contra hn
  have hs : ρ ≠ ρ.reflect.conjugate := by
    intro he
    apply hn
    exact ρ.conjugate_eq_reflect_iff.mp ((congrArg conjugate he).trans (conjugate_conjugate _))
  let S : Finset NontrivialZero := {ρ, ρ.reflect.conjugate}
  have he (σ : NontrivialZero) (hσ : σ ∈ S) : (σ : ℂ).im = (ρ : ℂ).im := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl <;> simp
  have H := sum_order_lt_of_conjugate_notMem S (T := |(ρ : ℂ).im|)
    (fun σ hσ ↦ by rw [he σ hσ]) (by
      intro σ hσ hc
      have eq := he σ.conjugate hc
      rw [coe_conjugate, conj_im, he σ hσ] at eq
      exact ρ.im_ne_zero (by linarith))
  rw [Finset.sum_pair hs, sq_abs, order_conjugate, order_reflect] at H
  linarith [ρ.one_le_order]

end NontrivialZero

/-- An unconditional finite-height instance of the critical-line criterion. -/
theorem RH_up_to_of_le {T : ℝ} (hT : T ≤ 37 / 4) : RH_up_to T := by
  refine ⟨fun z ↦ ?_⟩
  let ρ : NontrivialZero := ⟨z, riemannXi_eq_zero_iff.mpr
    ⟨⟨lt_trans (by norm_num) z.property.1.1, z.property.1.2⟩, z.property.2.2⟩⟩
  have h := (ρ.simple_and_critical_of_abs_im_le
    (by rw [abs_of_nonneg z.property.2.1.1]; exact z.property.2.1.2.trans hT)).2
  have hl : 0.5 < (ρ : ℂ).re := z.property.1.1
  linarith

/-- A quadratic bound for the counting function. In particular it is
effective at small heights, with no asymptotic cutoff. -/
theorem N_lt_quadratic (T : ℝ) : N T < 0.0231 * (1 + T ^ 2) := by
  classical
  let S := {ρ : NontrivialZero | (ρ : ℂ).re ∈ (Set.univ : Set ℝ) ∧ (ρ : ℂ).im ∈ Set.Ioo 0 T}
  have ht (ρ) (h : ρ ∈ S) : |(ρ : ℂ).im| ≤ T := by
    rw [abs_of_pos h.2.1]
    exact h.2.2.le
  have hf : S.Finite := (finite_height T).subset fun ρ h ↦ ht ρ h
  have h : N T = ∑ ρ ∈ hf.toFinset, (order ρ : ℝ) := by
    rw [N, zeroes_sum_eq_tsum (by simp), ← Finset.tsum_subtype' hf.toFinset
      (fun ρ ↦ (order ρ : ℝ)), hf.coe_toFinset]
    exact tsum_congr fun ρ ↦ mul_one _
  rw [h]
  refine sum_order_lt_of_conjugate_notMem _ (fun ρ hρ ↦ ht ρ (hf.mem_toFinset.mp hρ)) ?_
  intro ρ hρ hc
  have h₁ := (hf.mem_toFinset.mp hρ).2.1
  have h₂ := (hf.mem_toFinset.mp hc).2.1
  rw [NontrivialZero.coe_conjugate, conj_im] at h₂
  exact (neg_neg_of_pos h₁).not_ge h₂.le

/-- For the centered square both the height and the position in the
strip matter. Low zeros are critical, so the gap loses no quarter. -/
theorem NontrivialZero.centered_sq_re_lt (ρ : NontrivialZero) :
    (((ρ : ℂ) - 1/2) ^ 2).re < -(169 / 4) := by
  have he : (((ρ : ℂ) - 1/2) ^ 2).re = ((ρ : ℂ).re - 1/2)^2 - (ρ : ℂ).im^2 := by
    simp [sq]
  rw [he]
  rcases le_or_gt |(ρ : ℂ).im| (37 / 4) with h | h
  · rw [(ρ.simple_and_critical_of_abs_im_le h).2]
    nlinarith [ρ.abs_im_gt, sq_abs (ρ : ℂ).im]
  · nlinarith [sq_abs (ρ : ℂ).im, mul_pos ρ.strip.1 (sub_pos.mpr ρ.strip.2)]

private theorem mass_comparison (ρ : NontrivialZero) :
    mass ρ ≤ (order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2) ∧
      (mass ρ = (order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2) ↔ (ρ : ℂ).re = 1 / 2) := by
  rw [mass_eq]
  let x := (ρ : ℂ).re
  let t := (ρ : ℂ).im
  have ht : 4 < t ^ 2 := by nlinarith [ρ.abs_im_gt, sq_abs (ρ : ℂ).im]
  have hm : 0 < (order ρ : ℝ) := zero_lt_one.trans_le ρ.one_le_order
  have hs : 0 < 3 * t ^ 2 - x * (1 - x) := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hd : 0 < (x ^ 2 + t ^ 2) * ((1 - x) ^ 2 + t ^ 2) := by
    apply mul_pos <;> nlinarith [sq_nonneg x, sq_nonneg (1 - x)]
  have he : (x ^ 2 + t ^ 2) * ((1 - x) ^ 2 + t ^ 2) =
      (x * (1 - x) + t ^ 2) * (1 / 4 + t ^ 2) +
        (x - 1 / 2) ^ 2 * (3 * t ^ 2 - x * (1 - x)) := by ring
  rw [div_le_div_iff₀ hd (by positivity), div_eq_div_iff hd.ne' (by positivity), he,
    mul_add (order ρ : ℝ) (_ * _) (_ * _), mul_assoc (order ρ : ℝ) (_ + _) (_ + _),
    le_add_iff_nonneg_right, eq_comm (b := _ + _), add_eq_left]
  exact ⟨by positivity, by simp only [mul_eq_zero, hm.ne', hs.ne', false_or, or_false, sq_eq_zero_iff, sub_eq_zero]; rfl⟩

theorem NontrivialZero.sq_im_pos (ρ : NontrivialZero) : 0 < (ρ : ℂ).im ^ 2 := by
  nlinarith [ρ.abs_im_gt, sq_abs (ρ : ℂ).im]

theorem summable_order_div_sq_im :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) / (ρ : ℂ).im ^ 2) := by
  simpa only [zero_sub, neg_im, abs_neg, Real.rpow_two, inv_pow, sq_abs, ← div_eq_mul_inv] using
    summable_order_mul_abs_im_sub_inv_rpow 0 (p := 2) one_lt_two

/-- The same majorant controls denominators decreased by any fixed
constant, including shifted spectral parameters. -/
theorem summable_order_div_of_sq_im_le_add {d : NontrivialZero → ℝ} {C : ℝ}
    (hd : ∀ ρ : NontrivialZero, (ρ : ℂ).im ^ 2 ≤ d ρ + C) :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) / d ρ) :=
  summable_order_div_sq_im.div_of_le_add one_pos NontrivialZero.one_le_order
    NontrivialZero.sq_im_pos hd

theorem summable_height :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) :=
  summable_order_div_of_sq_im_le_add (C := -(1/4)) fun _ ↦ by linarith

/-- A sharp lower bound for the sum on the critical line at the same heights. -/
theorem le_tsum_height :
    2 + eulerMascheroniConstant - Real.log (4 * π) ≤
      ∑' ρ : NontrivialZero, (order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2) := by
  rw [← hasSum_mass.tsum_eq]
  exact hasSum_mass.summable.tsum_le_tsum (fun ρ ↦ (mass_comparison ρ).1) summable_height

end riemannZeta

open riemannZeta

/-- Equality in the height bound holds exactly when all zeros lie on the critical line. -/
theorem riemannHypothesis_iff_tsum_height :
    RiemannHypothesis ↔
      (∑' ρ : NontrivialZero, (order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) =
        2 + eulerMascheroniConstant - Real.log (4 * π) := by
  rw [riemannHypothesis_iff_riemannXi, ← hasSum_mass.tsum_eq]
  constructor
  · intro h
    exact tsum_congr fun ρ ↦ ((mass_comparison ρ).2.mpr (h ρ ρ.property)).symm
  intro h z hz
  let ρ : NontrivialZero := ⟨z, hz⟩
  by_contra hn
  have hlt := (mass_comparison ρ).1.lt_of_ne (mt (mass_comparison ρ).2.mp hn)
  exact (ne_of_lt (Summable.tsum_lt_tsum (fun σ ↦ (mass_comparison σ).1)
    hlt hasSum_mass.summable summable_height)) h.symm
