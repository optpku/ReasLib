/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Interval

public import ReasLib.Analysis.Fourier.Dini
import ReasLib.Analysis.Analytic.Sinc

/-!
# Finite Poisson summation

On one period the Dirichlet kernel divided by the real-line inversion
kernel has a removable singularity. Dini inversion therefore samples a
function at the integer in that period. Splitting the interval between
successive integers only requires differentiability at the sampling points.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace FourierTransform

/-- The symmetric Dirichlet kernel on the circle of period one. -/
def dirichletKernel (N : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ n ∈ Finset.range N, Real.cos (2 * π * (n + 1) * t)

@[fun_prop]
theorem continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  unfold dirichletKernel
  fun_prop

theorem dirichletKernel_sub (N : ℕ) (k : ℤ) (t : ℝ) :
    dirichletKernel N (k - t) = dirichletKernel N t := by
  unfold dirichletKernel
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show 2 * π * (n + 1) * (k - t) =
    (↑(((n : ℤ) + 1) * k) : ℝ) * (2 * π) - 2 * π * (n + 1) * t by push_cast; ring1,
    Real.cos_int_mul_two_pi_sub]

/-- Multiplication by the sine denominator avoids excluding integer arguments. -/
theorem dirichletKernel_mul_sin (N : ℕ) (t : ℝ) :
    dirichletKernel N t * Real.sin (π * t) = Real.sin ((2 * N + 1) * π * t) := by
  induction N with
  | zero => simp [dirichletKernel]
  | succ n ih =>
    have hs : dirichletKernel (n + 1) t = dirichletKernel n t +
        2 * Real.cos (2 * π * (n + 1) * t) := by
      simp [dirichletKernel, Finset.sum_range_succ, mul_add, add_assoc]
    rw [hs, add_mul, ih]
    push_cast
    rw [show (2 * ((n : ℝ) + 1) + 1) * π * t = 2 * π * (n + 1) * t + π * t by ring,
      show (2 * (n : ℝ) + 1) * π * t = 2 * π * (n + 1) * t - π * t by ring,
      Real.sin_add, Real.sin_sub]
    ring1

theorem dirichletKernel_mul_sinc (N : ℕ) (t : ℝ) :
    (↑(dirichletKernel N t) : ℂ) * ↑(Real.sinc (π * t)) =
      sincKernel ((2 * N + 1) * π) t := by
  by_cases ht : t = 0
  · subst t
    simp [dirichletKernel, Real.pi_ne_zero, add_comm]
  apply mul_right_cancel₀ (show (π : ℂ) * t ≠ 0 by exact_mod_cast mul_ne_zero Real.pi_ne_zero ht)
  rw [sincKernel_mul, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht),
    ← dirichletKernel_mul_sin]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E} {a b : ℝ}

private theorem tendsto_integral_cell (k : ℤ) (hab : a ≤ b) (ha : k - 1 < a)
    (ha' : a < k) (hb : b < k + 1) (hb' : (k : ℝ) ≠ b)
    (hc : ContinuousOn f (Icc a b)) (hd : (k : ℝ) < b → DifferentiableAt ℝ f k) :
    Tendsto (fun N ↦ ∫ t in a..b, (dirichletKernel N t : ℂ) • f t)
      atTop (𝓝 (if (k : ℝ) < b then f k else 0)) := by
  let w (t : ℝ) := (Real.sinc (π * (k - t)) : ℂ)
  let g (t : ℝ) := (w t)⁻¹ • f t
  have hw : ∀ t ∈ Icc a b, w t ≠ 0 := by
    intro t ht
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sinc_pos _).ne'
    rw [abs_mul, abs_of_pos Real.pi_pos]
    apply mul_lt_of_lt_one_right Real.pi_pos
    exact abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hwk : w k = 1 := by simp [w]
  have hg : ContinuousOn g (Icc a b) :=
    ((show Continuous w by unfold w; fun_prop).continuousOn.inv₀ hw).smul hc
  have hdg (hk : (k : ℝ) ∈ Icc a b) : DifferentiableAt ℝ g k := by
    have hdw : DifferentiableAt ℝ w k :=
      (Complex.ofRealCLM.differentiableAt.comp (k : ℝ) <| Real.analyticAt_sinc.differentiableAt.comp (f := fun t : ℝ ↦ π * (k - t))
        (k : ℝ) (by fun_prop))
    exact (hdw.inv (hw k hk)).smul (hd (lt_of_le_of_ne hk.2 hb'))
  have hmem : Icc a b ∈ 𝓝 (k : ℝ) ∨ (Icc a b)ᶜ ∈ 𝓝 (k : ℝ) := by
    rcases hb'.lt_or_gt with h | h
    · exact Or.inl (Icc_mem_nhds ha' h)
    exact Or.inr (isClosed_Icc.isOpen_compl.mem_nhds fun ht ↦ h.not_ge ht.2)
  have hlim := tendsto_setIntegral_sincKernel_smul measurableSet_Icc hmem
    (hg.integrableOn_compact isCompact_Icc) hg hdg
  have hval : (Icc a b).indicator g k = if (k : ℝ) < b then f k else 0 := by
    rcases hb'.lt_or_gt with h | h
    · rw [indicator_of_mem (show (k : ℝ) ∈ Icc a b from ⟨ha'.le, h.le⟩), ite_eq_left h]
      simp [g, hwk]
    rw [indicator_of_notMem (fun ht ↦ h.not_ge ht.2), ite_eq_right h.not_gt]
  have hfreq : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) * π) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_mul_const Real.pi_pos
  rw [hval] at hlim
  refine (hlim.comp hfreq).congr fun N ↦ ?_
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [← dirichletKernel_mul_sinc, dirichletKernel_sub, mul_smul]
  exact congrArg ((dirichletKernel N t : ℂ) • ·) (smul_inv_smul₀ (hw t ht) (f t))

/-- Integrating the Dirichlet kernel samples the integer points of an
interval. Its endpoints may be arbitrarily close to integers. -/
theorem tendsto_integral_dirichletKernel_smul (hab : a ≤ b)
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ k : ℤ, (k : ℝ) ∈ Ioo a b → DifferentiableAt ℝ f k) :
    Tendsto (fun N ↦ ∫ t in a..b, (dirichletKernel N t : ℂ) • f t)
      atTop (𝓝 (∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f k)) := by
  suffices ∀ n : ℕ, ⌊b⌋ - ⌊a⌋ ≤ n →
      Tendsto (fun N ↦ ∫ t in a..b, (dirichletKernel N t : ℂ) • f t)
        atTop (𝓝 (∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f k)) from
    this (⌊b⌋ - ⌊a⌋).toNat (by omega)
  intro n
  induction n using Nat.strong_induction_on generalizing b with
  | h m ih =>
    intro hn
    have hle := Int.floor_mono hab
    by_cases he : ⌊a⌋ = ⌊b⌋
    · have h₁ : (↑(⌊a⌋ + 1) : ℝ) - 1 < a := by
        push_cast
        linarith [(Int.floor_le a).lt_of_ne (ha ⌊a⌋).symm]
      have h₂ : a < (↑(⌊a⌋ + 1) : ℝ) := by simp
      have h₃ : b < (↑(⌊a⌋ + 1) : ℝ) := by simp [he]
      have h := tendsto_integral_cell (⌊a⌋ + 1) hab h₁ h₂ (by linarith) h₃.ne' hc
        (fun hk ↦ (h₃.not_gt hk).elim)
      rw [ite_eq_right h₃.not_gt] at h
      simpa only [he, Finset.Ioc_self, Finset.sum_empty] using h
    let k := ⌊b⌋
    have hk : a < (k : ℝ) := (Int.lt_floor_add_one a).trans_le (by
      exact_mod_cast (show ⌊a⌋ + 1 ≤ k by dsimp [k]; omega))
    have hb₁ : (k : ℝ) < b := (Int.floor_le b).lt_of_ne (hb k).symm
    obtain ⟨c, hc₀, hck⟩ := exists_between (max_lt hk (sub_lt_self (k : ℝ) zero_lt_one))
    obtain ⟨hac, hkc⟩ := max_lt_iff.mp hc₀
    have hcb := hck.trans hb₁
    have hcf : ⌊c⌋ = k - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; exact hkc.le, by push_cast; linarith⟩
    have hcn (j : ℤ) : c ≠ j := by
      rintro rfl
      rw [Int.floor_intCast] at hcf
      rw [hcf] at hkc
      push_cast at hkc
      exact hkc.false
    have hleft := ih (m - 1) (by omega) hac.le hcn (hc.mono (Icc_subset_Icc_right hcb.le))
      (fun j hj ↦ hd j ⟨hj.1, hj.2.trans hcb⟩) (by rw [hcf]; dsimp [k]; omega)
    have hright := tendsto_integral_cell k hcb.le hkc hck (Int.lt_floor_add_one b) hb₁.ne
      (hc.mono (Icc_subset_Icc_left hac.le)) (fun _ ↦ hd k ⟨hk, hb₁⟩)
    have heq : Finset.Ioc ⌊a⌋ ⌊b⌋ = insert k (Finset.Ioc ⌊a⌋ ⌊c⌋) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert, hcf, k]
      omega
    rw [ite_eq_left hb₁] at hright
    rw [heq, Finset.sum_insert (by simp [hcf]), add_comm]
    refine (hleft.add hright).congr fun N ↦ ?_
    have hi : ContinuousOn (fun t ↦ (dirichletKernel N t : ℂ) • f t) (Icc a b) :=
      (Complex.continuous_ofReal.comp (continuous_dirichletKernel N)).continuousOn.smul hc
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hi.mono (Icc_subset_Icc_right hcb.le)).intervalIntegrable_of_Icc hac.le)
      ((hi.mono (Icc_subset_Icc_left hac.le)).intervalIntegrable_of_Icc hcb.le)

omit [CompleteSpace E] in
/-- Pairing the frequencies of a truncated function gives the cosine integral. -/
theorem fourier_indicator_add_neg (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ξ : ℝ) :
    𝓕 ((Icc a b).indicator f) ξ + 𝓕 ((Icc a b).indicator f) (-ξ) =
      ∫ t in a..b, ((2 : ℂ) * ↑(Real.cos (2 * π * ξ * t))) • f t := by
  have hi (ξ : ℝ) : IntegrableOn (fun t ↦ (𝐞 (-ξ * t) : ℂ) • f t) (Icc a b) :=
    ((continuous_subtype_val.comp (continuous_fourierChar.comp
      (continuous_const.mul continuous_id'))).continuousOn.smul hc).integrableOn_compact
      isCompact_Icc
  rw [fourier_indicator_eq_integral_fourierChar measurableSet_Icc,
    fourier_indicator_eq_integral_fourierChar measurableSet_Icc, ← integral_add (hi ξ) (hi (-ξ)),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [← add_smul, Complex.ofReal_cos, Complex.cos, fourierChar_apply, fourierChar_apply]
  congr 1
  push_cast
  rw [neg_neg, neg_mul, mul_neg, neg_mul, ← mul_assoc (2 * (π : ℂ))]
  rw [neg_mul (2 * (π : ℂ) * ξ * t)]
  ring1

/-- Finite Poisson summation, with a symmetric cutoff in frequency.
The limit is taken in the target Banach space. -/
theorem tendsto_fourier_indicator_sum (hab : a ≤ b)
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ k : ℤ, (k : ℝ) ∈ Ioo a b → DifferentiableAt ℝ f k) :
    let F := 𝓕 ((Icc a b).indicator f)
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (F (n + 1) + F (-(n + 1))))
      atTop (𝓝 ((∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f k) - ∫ t in a..b, f t)) := by
  intro F
  have h := tendsto_integral_dirichletKernel_smul hab ha hb hc hd
  refine (h.sub_const (∫ t in a..b, f t)).congr fun N ↦ ?_
  dsimp only [F]
  simp_rw [fourier_indicator_add_neg hab hc]
  have hi : IntervalIntegrable (fun t ↦ (dirichletKernel N t : ℂ) • f t) volume a b :=
    ((Complex.continuous_ofReal.comp (continuous_dirichletKernel N)).continuousOn.smul
      hc).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hi (hc.intervalIntegrable_of_Icc hab),
    ← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro t _
    simp only [dirichletKernel, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_ofNat, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left,
      Finset.mul_sum, Finset.sum_smul]
  · intro n _
    exact ((show Continuous (fun t : ℝ ↦ (2 : ℂ) * ↑(Real.cos (2 * π * (n + 1) * t))) by
      fun_prop).continuousOn.smul hc).intervalIntegrable_of_Icc hab

/-- On the positive half-line, the symmetric partial sums recover the
difference between the sum over natural numbers and the integral. -/
theorem tendsto_fourier_indicator_sum_nat (ha₀ : 0 ≤ a) (hab : a ≤ b)
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) :
    let F := 𝓕 ((Icc a b).indicator f)
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (F (n + 1) + F (-(n + 1))))
      atTop (𝓝 ((∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k) - ∫ t in a..b, f t)) := by
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k = ∑ k ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f k := by
    rw [← Int.natCast_floor_eq_floor ha₀, ← Int.natCast_floor_eq_floor (ha₀.trans hab)]
    refine Finset.sum_bij' (fun n _ ↦ (n : ℤ)) (fun n _ ↦ n.toNat) ?_ ?_ ?_ ?_ ?_
    all_goals intros; simp_all only [Finset.mem_Ioc, Int.cast_natCast]
    all_goals omega
  rw [hsum]
  exact tendsto_fourier_indicator_sum hab ha hb hc (fun k ↦ hd k)

end FourierTransform

/-- Integer frequencies have the same character at every midpoint of
an integer cell. Negative frequencies give the same sign. -/
theorem Real.fourierChar_int_mul_of_fract_eq_half {t : ℝ} (ht : Int.fract t = 1 / 2) (n : ℤ) :
    (𝐞 (n * t) : ℂ) = (-1) ^ n := by
  have he : (𝐞 t : ℂ) = -1 := by
    obtain ⟨_, _, k, hk⟩ := Int.fract_eq_iff.mp ht
    rw [fourierChar_apply, show t = 1 / 2 + k by linarith]
    push_cast
    rw [show 2 * (π : ℂ) * (1 / 2 + k) * Complex.I =
      k * (2 * π * Complex.I) + π * Complex.I by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  rw [← he, fourierChar_apply, fourierChar_apply, ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring
