/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.ArithmeticFunction.Summatory
public import ReasLib.Analysis.Asymptotics.Dilates
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries

/-!
# The prime number theorem for Möbius and Liouville

The logarithmic Möbius identity transfers the prime number theorem for
Chebyshev's function to the Mertens function. Its reciprocal-square dilates
give Liouville's summatory function. A finite hyperbola split treats the
weights `μ n / n`. A bound of order `x / (log x)²` for the Chebyshev error gives
a bound of order `x / log x` for both the Möbius and Liouville sums.
-/

public section

open Filter Finset Real Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.zeta Chebyshev

namespace ArithmeticFunction

/-- The pointwise product of Möbius and the logarithm as a Dirichlet convolution. -/
theorem moebius_pmul_log :
    (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = (μ : ArithmeticFunction ℝ) * -Λ := by
  have he : ((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * ζ = -Λ := by
    ext n
    simp only [coe_mul_zeta_apply, pmul_apply, intCoe_apply, sum_moebius_mul_log_eq, neg_apply]
  rw [← he, mul_comm (μ : ArithmeticFunction ℝ), mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

/-- A logarithmic summation identity for the Mertens function. -/
theorem summatory_moebius_mul_log {x : ℝ} (hx : 1 ≤ x) :
    (moebius.summatory x : ℝ) * Real.log x =
      ∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * (Real.log (x / k) - ψ (x / k)) := by
  have he := congrArg (fun f : ArithmeticFunction ℝ ↦ f.summatory x) moebius_pmul_log
  change ((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log).summatory x =
    ((μ : ArithmeticFunction ℝ) * -Λ).summatory x at he
  rw [summatory_mul] at he
  simp only [summatory, pmul_apply, intCoe_apply, log_apply, neg_apply, sum_neg_distrib,
    mul_neg] at he
  have hlog : (∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * Real.log (x / k)) =
      (moebius.summatory x : ℝ) * Real.log x -
        ∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * Real.log k := by
    rw [summatory, Int.cast_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun k hk ↦ by
      rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (mem_Ioc.mp hk).1.ne'), mul_sub]
  simp only [mul_sub, sum_sub_distrib, hlog, he, Chebyshev.psi]
  abel

private theorem abs_sum_moebius_mul_le (s : Finset ℕ) (f : ℕ → ℝ) :
    |∑ k ∈ s, (μ k : ℝ) * f k| ≤ ∑ k ∈ s, |f k| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun k _ ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := k))

/-- The first two terms in the logarithmic identity each cost at most `x`. -/
theorem abs_summatory_moebius_mul_log_le {x : ℝ} (hx : 1 ≤ x) :
    |(moebius.summatory x : ℝ) * Real.log x| ≤
      2 * x + ∑ k ∈ Icc 1 ⌊x⌋₊, |ψ (x / k) - x / k| := by
  have hx₀ := zero_le_one.trans hx
  have hlog : |∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * Real.log (x / k)| ≤ x := by
    refine (abs_sum_moebius_mul_le _ _).trans ?_
    rw [← Icc_succ_left_eq_Ioc]
    change ∑ k ∈ Icc 1 ⌊x⌋₊, |Real.log (x / k)| ≤ x
    have hk (k : ℕ) (h : k ∈ Icc 1 ⌊x⌋₊) : 1 ≤ x / k :=
      (one_le_div (Nat.cast_pos.mpr (mem_Icc.mp h).1)).mpr
        ((Nat.le_floor_iff hx₀).mp (mem_Icc.mp h).2)
    rw [sum_congr rfl (g := fun k : ℕ ↦ Real.log (x / k))
      (fun k h ↦ abs_of_nonneg (Real.log_nonneg (hk k h))),
      ← Real.log_prod (fun (k : ℕ) h ↦ (zero_lt_one.trans_le (hk k h)).ne')]
    norm_num [prod_div_distrib]
    erw [← Nat.cast_prod, prod_Ico_id_eq_factorial]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr
      (Real.pow_div_factorial_le_exp x hx₀ ⌊x⌋₊)
  have hdiv : |x * ∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) / k| ≤ x := by
    rw [abs_mul, abs_of_nonneg hx₀]
    exact mul_le_of_le_one_right hx₀ (abs_sum_moebius_div_le_one _)
  have he : (moebius.summatory x : ℝ) * Real.log x =
      (∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * Real.log (x / k)) -
      x * (∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) / k) -
      ∑ k ∈ Ioc 0 ⌊x⌋₊, (μ k : ℝ) * (ψ (x / k) - x / k) := by
    rw [summatory_moebius_mul_log hx, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he, two_mul, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hlog hdiv))
    (abs_sum_moebius_mul_le _ _))

end ArithmeticFunction

private theorem Chebyshev.psi_sub_id_bounded (A : ℝ) (_hA : 1 ≤ A) :
    ∃ C, ∀ y ∈ Set.Icc 1 A, ‖ψ y - y‖ ≤ C := by
  refine ⟨ψ A + A, fun y hy ↦ ?_⟩
  rw [Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Chebyshev.psi_nonneg y), abs_of_nonneg (zero_le_one.trans hy.1)]
  exact add_le_add (Chebyshev.psi_mono hy.2) hy.2

/-- The harmonic dilates of the prime number theorem error are negligible
on the `x log x` scale. -/
theorem Chebyshev.sum_abs_psi_sub_isLittleO (hψ : ψ ~[atTop] id) :
    (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, |ψ (x / k) - x / k|) =o[atTop] fun x ↦ x * Real.log x := by
  have h : (fun x ↦ ψ x - x) =o[atTop] id := hψ
  exact h.sum_norm_div_natCast Chebyshev.psi_sub_id_bounded

namespace ArithmeticFunction

/-- A prime number theorem for `ψ` implies the Mertens estimate. -/
theorem summatory_moebius_isLittleO_of_psi (hψ : ψ ~[atTop] id) :
    (fun x : ℝ ↦ (moebius.summatory x : ℝ)) =o[atTop] id := by
  have hc : (fun _ : ℝ ↦ (2 : ℝ)) =o[atTop] Real.log :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_atTop))
  have h := (hc.mul_isBigO (isBigO_refl id atTop))
  have hl : (fun x : ℝ ↦ 2 * x) =o[atTop] fun x ↦ x * Real.log x :=
    h.congr (fun _ ↦ rfl) (fun _ ↦ mul_comm _ _)
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [(hl.add (Chebyshev.sum_abs_psi_sub_isLittleO hψ)).def hε,
    eventually_gt_atTop 1] with x h hx
  apply le_of_mul_le_mul_right _ (Real.log_pos hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (zero_lt_one.trans hx), mul_assoc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos
    (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx))] at h
  have hb := abs_summatory_moebius_mul_log_le hx.le
  rw [abs_mul, abs_of_pos (Real.log_pos hx)] at hb
  exact hb.trans ((le_abs_self _).trans h)


/-- Summable dilation by `1 / d²` transfers the Mertens estimate to Liouville. -/
theorem summatory_liouville_isLittleO_of_psi (hψ : ψ ~[atTop] id) :
    (fun x : ℝ ↦ (liouville.summatory x : ℝ)) =o[atTop] id := by
  have hm := summatory_moebius_isLittleO_of_psi hψ
  have hb (x : ℝ) (hx : 0 ≤ x) : |(moebius.summatory x : ℝ)| ≤ 1 * x := by
    rw [one_mul]
    exact abs_summatory_intCast_le (fun _ ↦ abs_moebius_le_one) hx
  have h := hm.tsum_dilates hb (fun d : ℕ ↦ inv_nonneg.mpr (sq_nonneg (d : ℝ)))
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  refine h.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [summatory_liouville, Int.cast_sum]
  simp only [← div_eq_mul_inv]
  refine tsum_eq_sum fun d hd ↦ ?_
  rcases d.eq_zero_or_pos with rfl | hp
  · simp [summatory]
  have hlt : ⌊x⌋₊ < d ^ 2 :=
    lt_of_not_ge fun hle ↦ hd (mem_Icc.mpr ⟨hp, Nat.le_sqrt.mpr (by simpa [sq] using hle)⟩)
  rw [summatory, ← Nat.cast_pow, Nat.floor_div_natCast, Nat.div_eq_of_lt hlt]
  simp

/-- The long tail in the floor sum has only finitely many rows after
transposition. Each is a difference of two dilates of the Mertens function. -/
theorem sum_moebius_mul_floor_tail_isLittleO_of_psi (hψ : ψ ~[atTop] id)
    {K : ℕ} (hK : 0 < K) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc ⌊x / K⌋₊ ⌊x⌋₊, (μ n : ℝ) * ⌊x / n⌋) =o[atTop] id := by
  have hm (k : ℕ) (hk : 0 < k) :
      (fun x : ℝ ↦ (μ : ArithmeticFunction ℝ).summatory (x / k)) =o[atTop] id := by
    have h := (summatory_moebius_isLittleO_of_psi hψ).comp_tendsto
      (tendsto_id.atTop_div_const (Nat.cast_pos.mpr hk : 0 < (k : ℝ)))
    have ho : (fun x : ℝ ↦ x / k) =O[atTop] id := by
      simpa only [div_eq_inv_mul, id] using (isBigO_refl id atTop).const_mul_left (k : ℝ)⁻¹
    simpa only [Function.comp_def, id, summatory, intCoe_apply, Int.cast_sum] using!
      h.trans_isBigO ho
  have h := IsLittleO.sum (s := Ico 1 K)
    (A := fun (k : ℕ) (x : ℝ) ↦ (μ : ArithmeticFunction ℝ).summatory (x / k) -
      (μ : ArithmeticFunction ℝ).summatory (x / K))
    (fun k hk ↦ (hm k (mem_Ico.mp hk).1).sub (hm K hK))
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Finset.sum_apply]
  have he := sum_Ioc_mul_summatory_tail (μ : ArithmeticFunction ℝ)
    (ζ : ArithmeticFunction ℝ) x hK
  have hk (k : ℕ) (hk : k ∈ Ico 1 K) : (ζ : ArithmeticFunction ℝ) k = 1 := by
    simp [zeta_apply_ne (Nat.ne_of_gt (mem_Ico.mp hk).1)]
  rw [sum_congr rfl (g := fun k : ℕ ↦
    ((μ : ArithmeticFunction ℝ).summatory (x / k) -
      (μ : ArithmeticFunction ℝ).summatory (x / K)) * (ζ : ArithmeticFunction ℝ) k)
    (fun k h ↦ by rw [hk _ h, mul_one]), ← he]
  exact sum_congr rfl fun n _ ↦ by
    rw [intCoe_apply, summatory_zeta, ← Int.natCast_floor_eq_floor (by positivity)]
    simp

/-- A second consequence is cancellation with the reciprocal weight `1 / n`. -/
theorem sum_moebius_div_isLittleO_of_psi (hψ : ψ ~[atTop] id) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) / n) =o[atTop] fun _ ↦ (1 : ℝ) := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hp := (one_div_pos.mpr hε).trans hK
  have hK₀ := Nat.cast_pos.mp hp
  have hδ : 0 < ε - 1 / K := sub_pos.mpr ((div_lt_iff₀ hp).mpr
    ((div_lt_iff₀ hε).mp hK |>.trans_eq (mul_comm _ _)))
  have ht := (isLittleO_const_id_atTop 1).sub
    (sum_moebius_mul_floor_tail_isLittleO_of_psi hψ hK₀)
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.atTop_mul_const hp).eventually
    (ht.def hδ)] with x hx h
  have hle : x ≤ x * K := le_mul_of_one_le_right (zero_le_one.trans hx) (Nat.one_le_cast.mpr hK₀)
  have hf := sum_moebius_mul_floor (hx.trans hle)
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hle)] at hf
  have h₀ : 0 < x * K := zero_lt_one.trans_le (hx.trans hle)
  simp only [id, mul_div_cancel_right₀ _ hp.ne', Real.norm_eq_abs, abs_of_pos h₀] at h
  rw [← eq_sub_of_add_eq hf] at h
  have hb := abs_sum_moebius_mul_fract_le (Ioc 0 ⌊x⌋₊) (fun n ↦ x * K / n)
  rw [← mul_sum_moebius_div_sub_sum_floor, Nat.card_Ioc, Nat.sub_zero] at hb
  rw [Real.norm_eq_abs, norm_one, mul_one]
  apply le_of_mul_le_mul_left _ h₀
  rw [← abs_of_pos h₀, ← abs_mul, abs_of_pos h₀]
  have hl := (abs_sub_abs_le_abs_sub _ _).trans hb
  have he : (ε - 1 / K) * (x * K) = x * K * ε - x := by field_simp
  rw [he] at h
  linarith only [hl, h, Nat.floor_le (zero_le_one.trans hx)]

/-- A saving of two logarithms for the Chebyshev error yields a saving of one
for the Mertens function. -/
theorem summatory_moebius_isBigO_of_psi
    (hψ : (ψ - id) =O[atTop] fun x : ℝ ↦ x / Real.log x ^ 2) :
    (fun x : ℝ ↦ (moebius.summatory x : ℝ)) =O[atTop] fun x ↦ x / Real.log x := by
  obtain ⟨C, hC⟩ := (hψ.sum_norm_div_natCast Chebyshev.psi_sub_id_bounded).bound
  refine IsBigO.of_bound (2 + C) ?_
  filter_upwards [hC, eventually_gt_atTop 1] with x h hx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _), id, Real.norm_of_nonneg hx₀.le] at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ hl,
    add_mul]
  have hb := abs_summatory_moebius_mul_log_le hx.le
  rw [abs_mul, abs_of_pos hl] at hb
  exact hb.trans (add_le_add le_rfl h)

/-- A logarithmic saving survives summation over square divisors. In the range
`d² ≤ x`, write `log x = log (x / d²) + 2 log d`. The extra weight is summable
because `log d / d²` is bounded by a constant times `d ^ (-3/2)`. -/
theorem summatory_powDivisorConvolution_two_isBigO_div_log {f g : ArithmeticFunction ℤ}
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1)
    (h : (fun x : ℝ ↦ (g.summatory x : ℝ)) =O[atTop] fun x ↦ x / Real.log x) :
    (fun x : ℝ ↦ ((powDivisorConvolution 2 f g).summatory x : ℝ)) =O[atTop]
      fun x ↦ x / Real.log x := by
  obtain ⟨C₀, hC₀, h₀⟩ := h.exists_nonneg
  obtain ⟨A, hA⟩ := eventually_atTop.1 h₀.bound
  let C := max C₀ (Real.log (max 1 A))
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hb (y : ℝ) (hy : 1 ≤ y) : |(g.summatory y : ℝ)| * Real.log y ≤ C * y := by
    have hy₀ := zero_lt_one.trans_le hy
    rcases le_or_gt y (max 1 A) with hyA | hAy
    · rw [mul_comm C]
      exact mul_le_mul (abs_summatory_intCast_le hg hy₀.le)
        ((Real.log_le_log hy₀ hyA).trans (le_max_right _ _)) (Real.log_nonneg hy) hy₀.le
    have hl := Real.log_pos ((le_max_left _ _).trans_lt hAy)
    have he := hA y ((le_max_right _ _).trans hAy.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
      le_div_iff₀ hl] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy₀.le)
  let B (n : ℕ) := C / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hs : Summable B := by
    simpa only [B, mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C).add
        ((Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left 4)
  refine IsBigO.of_bound (∑' n, B n) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [summatory_powDivisorConvolution_two, Int.cast_sum, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ hl]
  have hmajor (d : ℕ) (hd : d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊)) :
      |((f d * g.summatory (x / (d : ℝ)^2) : ℤ) : ℝ)| * Real.log x ≤ B d * x := by
    obtain ⟨hd₀, hdx⟩ := mem_Icc.mp hd
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
    have hle : (d : ℝ)^2 ≤ x := by
      have := (Nat.le_floor_iff hx₀.le).mp (Nat.le_sqrt.mp hdx)
      simpa only [sq, Nat.cast_mul] using this
    have hy := (one_le_div (pow_pos hd' 2)).mpr hle
    have hlog : (2 * Real.log d) / (d : ℝ)^2 ≤ 4 / (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, Real.rpow_sub hd', Real.rpow_two,
        div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [Real.log_le_rpow_div hd'.le (show (0 : ℝ) < 1 / 2 by norm_num)]
    rw [Int.cast_mul, abs_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
      (show |(f d : ℝ)| ≤ 1 by exact_mod_cast hf d)) hl.le).trans
    have hid : Real.log x = Real.log (x / (d : ℝ)^2) + 2 * Real.log d := by
      rw [Real.log_div hx₀.ne' (by positivity), Real.log_pow]
      norm_num
    rw [hid, mul_add]
    refine (add_le_add (hb _ hy) (mul_le_mul_of_nonneg_right
      (abs_summatory_intCast_le hg (zero_le_one.trans hy))
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg d)))).trans ?_
    exact (show C * (x / (d : ℝ)^2) + x / (d : ℝ)^2 * (2 * Real.log d) =
      (C / (d : ℝ)^2 + 2 * Real.log d / (d : ℝ)^2) * x by ring).trans_le
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hlog) hx₀.le)
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hl.le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hmajor).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ ↦ by unfold B; positivity)) hx₀.le

end ArithmeticFunction
