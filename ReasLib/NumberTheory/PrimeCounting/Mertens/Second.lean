/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.PrimeCounting.Mertens.First
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Partial summation for Mertens' second theorem

The weight `1 / log n` transforms a logarithmic main term into a
double logarithm. The oscillation of the first remainder, divided by
`log x`, controls the second remainder. Both the prime sum and the
von Mangoldt sum follow from this single estimate.

-/

@[expose] public section

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

open MeasureTheory
attribute [local fun_prop] measurable_from_top

/-- The constant term produced by partial summation. -/
noncomputable def logWeightConstant (E : ℝ → ℝ) :=
  (∫ t in Set.Ioi 2, E t / (t * log t ^ 2)) + 1 - log (log 2)

private theorem integrable_weight {x : ℝ} (hx : 2 ≤ x) (c : ℝ) :
    IntegrableOn (fun t ↦ c / (t * log t ^ 2)) (Set.Ioi x) := by
  simpa only [IntegrableOn, div_eq_mul_inv, mul_inv, mul_assoc] using
    (integrableOn_inv_div_log_sq_Ioi (show 1 < x by linarith)).const_mul c

private theorem integral_weight {x : ℝ} (hx : 2 ≤ x) (c : ℝ) :
    ∫ t in Set.Ioi x, c / (t * log t ^ 2) = c / log x := by
  simp only [div_eq_mul_inv, mul_inv]
  rw [integral_const_mul]
  simp_rw [← div_eq_mul_inv, integral_inv_div_log_sq_Ioi (show 1 < x by linarith), div_eq_mul_inv]

variable {E : ℝ → ℝ} {a b x : ℝ}

/-- A bounded first remainder gives sharp two-sided bounds on its weighted tail. -/
theorem integral_error_mem_Icc (hm : Measurable E)
    (hb : ∀ t ≥ 2, E t ∈ Set.Icc a b) (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ E t / (t * log t ^ 2)) (Set.Ioi x) ∧
    (∫ t in Set.Ioi x, E t / (t * log t ^ 2)) ∈ Set.Icc (a / log x) (b / log x) := by
  have hl : ∀ t ∈ Set.Ioi x, a / (t * log t ^ 2) ≤ E t / (t * log t ^ 2) := by
    intro t ht
    have ht' := hx.trans (Set.mem_Ioi.mp ht).le
    exact div_le_div_of_nonneg_right (hb t ht').1 (by positivity)
  have hu : ∀ t ∈ Set.Ioi x, E t / (t * log t ^ 2) ≤ b / (t * log t ^ 2) := by
    intro t ht
    have ht' := hx.trans (Set.mem_Ioi.mp ht).le
    exact div_le_div_of_nonneg_right (hb t ht').2 (by positivity)
  have hI : IntegrableOn (fun t ↦ E t / (t * log t ^ 2)) (Set.Ioi x) := integrable_of_le_of_le
    (f := fun t ↦ E t / (t * log t ^ 2)) (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono hl)
    ((ae_restrict_mem measurableSet_Ioi).mono hu)
    (integrable_weight hx a) (integrable_weight hx b)
  refine ⟨hI, ?_⟩
  rw [← integral_weight hx a, ← integral_weight hx b]
  exact ⟨setIntegral_mono_on (integrable_weight hx a) hI measurableSet_Ioi hl,
    setIntegral_mono_on hI (integrable_weight hx b) measurableSet_Ioi hu⟩

/-- Partial summation including the exact constant, tail identity and error bound. -/
theorem sum_div_log_error {f : ℕ → ℝ} (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hE : ∀ t ≥ 2, ∑ n ∈ Ioc 0 ⌊t⌋₊, f n = log t + E t)
    (hm : Measurable E) (hb : ∀ t ≥ 2, E t ∈ Set.Icc a b) (hx : 2 ≤ x) :
    let R := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n / log n - log (log x) - logWeightConstant E
    R = E x / log x - ∫ t in Set.Ioi x, E t / (t * log t ^ 2) ∧
    |R| ≤ (b - a) / log x := by
  have hlog : 0 < log x := log_pos (by linarith)
  have hsum (t : ℝ) (ht : 2 ≤ t) : ∑ n ∈ Icc 0 ⌊t⌋₊, f n = log t + E t := by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), h₀, zero_add, hE t ht]
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ / log t) (Set.Icc 2 x) := by
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    have := log_pos (show 1 < t by linarith [ht.1])
    fun_prop (disch := positivity)
  have hAbel := sum_mul_eq_sub_integral_mul₁ f (f := fun t ↦ (log t)⁻¹) h₀ h₁ x
    (fun t ht ↦ differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1]))
    (by
      rw [deriv_inv_log]
      apply ContinuousOn.integrableOn_Icc
      intro t ht
      have ht' : 0 < t := by linarith [ht.1]
      have := log_pos (show 1 < t by linarith [ht.1])
      fun_prop (disch := positivity))
  have hi : (∫ t in Set.Ioc 2 x, deriv (fun u ↦ (log u)⁻¹) t * ∑ n ∈ Icc 0 ⌊t⌋₊, f n)
      = -((log (log x) - log (log 2)) + ∫ t in 2..x, E t / (t * log t ^ 2)) := by
    have hI := (integral_error_mem_Icc hm hb le_rfl).1
    rw [← integral_inv_div_log (show (1 : ℝ) < 2 by norm_num) (show 1 < x by linarith),
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
      ← integral_add (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hI.mono_set Set.Ioc_subset_Ioi_self),
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hgt := ht.1.le
    have := log_pos (show 1 < t by linarith)
    rw [deriv_inv_log_apply, hsum t hgt]
    field
  rw [hi, hsum x hx, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), h₀, mul_zero, zero_add] at hAbel
  obtain ⟨hI, hu, hv⟩ := integral_error_mem_Icc hm hb hx
  have hmain : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n / log n - log (log x) - logWeightConstant E =
      E x / log x - ∫ t in Set.Ioi x, E t / (t * log t ^ 2) := by
    rw [show (fun n : ℕ ↦ f n / log n) = fun n : ℕ ↦ (log n)⁻¹ * f n from
        funext fun n ↦ by rw [div_eq_mul_inv, mul_comm],
      hAbel, logWeightConstant,
      ← intervalIntegral.integral_interval_add_Ioi (integral_error_mem_Icc hm hb le_rfl).1 hI]
    field_simp
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain, abs_le, sub_div]
  have hl := div_le_div_of_nonneg_right (hb x hx).1 hlog.le
  have hr := div_le_div_of_nonneg_right (hb x hx).2 hlog.le
  constructor <;> linarith

/-- The constant in the reciprocal-prime expansion. -/
noncomputable def _root_.meisselMertensConstant := logWeightConstant E₁p

noncomputable def E₂p (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - log (log x) - meisselMertensConstant

noncomputable def E₂Λ (x : ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / (d * log d) - log (log x) - logWeightConstant E₁Λ

private theorem first_prime_bounds (x : ℝ) (hx : 2 ≤ x) :
    E₁p x ∈ Set.Icc (-2 - E₁) (log 4 + 4) :=
  ⟨E₁p.ge (by linarith), E₁p.le (by linarith)⟩

theorem meisselMertensConstant_mem_Icc :
    meisselMertensConstant ∈ Set.Icc
      ((-2 - E₁) / log 2 + 1 - log (log 2)) ((log 4 + 4) / log 2 + 1 - log (log 2)) := by
  obtain ⟨ha, hb⟩ := (integral_error_mem_Icc (by fun_prop) first_prime_bounds le_rfl).2
  unfold meisselMertensConstant logWeightConstant
  constructor <;> linarith

theorem E₂Λ.eq_and_bound (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t ^ 2) ∧
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
  simpa only [E₂Λ, div_div, show log 4 + 4 - -2 = log 4 + 6 by ring] using sum_div_log_error
    (f := fun n ↦ Λ n / n) (a := -2) (b := log 4 + 4)
    (by simp) (by simp) (fun t _ ↦ sum_mangoldt_div_eq t) (by fun_prop)
    (fun _ ht ↦ ⟨E₁Λ.ge (by linarith), E₁Λ.le (by linarith)⟩) hx

theorem E₂p.eq_and_bound (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t ^ 2) ∧
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
  have hp (p : ℕ) : (if p.Prime then log p / p else 0) / log p =
      if p.Prime then (1 : ℝ) / p else 0 := by
    split_ifs with h
    · have := (log_pos (show 1 < (p : ℝ) by exact_mod_cast h.one_lt)).ne'
      field
    · exact zero_div _
  simpa only [E₂p, meisselMertensConstant, hp, sum_filter,
    show log 4 + 4 - (-2 - E₁) = log 4 + 6 + E₁ by ring] using sum_div_log_error
    (f := fun p ↦ if p.Prime then log p / p else 0) (by simp) (by simp)
    (fun t _ ↦ by rw [← sum_filter, sum_log_prime_div_eq]) (by fun_prop)
    first_prime_bounds hx

theorem error_isBigO {c : ℝ} (h : ∀ x ≥ (2 : ℝ), |E x| ≤ c / log x) :
    E =O[atTop] fun x ↦ 1 / log x := by
  refine isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa only [norm_one, norm_div, mul_one_div, norm_eq_abs, abs_of_pos
    (log_pos (show 1 < x by linarith))] using h x hx

theorem E₂Λ.bound : E₂Λ =O[atTop] fun x ↦ 1 / log x :=
  error_isBigO (fun _ hx ↦ (E₂Λ.eq_and_bound hx).2)

theorem E₂p.bound : E₂p =O[atTop] fun x ↦ 1 / log x :=
  error_isBigO (fun _ hx ↦ (E₂p.eq_and_bound hx).2)

theorem E₂Λ.bound' : E₂Λ =o[atTop] fun _ ↦ (1 : ℝ) :=
  E₂Λ.bound.trans_isLittleO (by simpa only [one_div] using inv_log_isLittleO_one)

theorem E₂p.bound' : E₂p =o[atTop] fun _ ↦ (1 : ℝ) :=
  E₂p.bound.trans_isLittleO (by simpa only [one_div] using inv_log_isLittleO_one)

/-- Explicit uniform bound and the two asymptotic forms of a logarithmic estimate. -/
theorem asymptotics_of_log_log_error {f : ℝ → ℝ} {c C : ℝ}
    (h : ∀ x ≥ 2, |f x - log (log x) - c| ≤ C / log x) :
    (∀ x ≥ 2, |f x - log (log x)| ≤ |c| + C / log 2) ∧
    (fun x ↦ f x - log (log x)) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
    f ~[atTop] (fun x ↦ log (log x)) := by
  have hC : 0 ≤ C := by
    simpa only [zero_mul] using (le_div_iff₀ (log_pos (show (1 : ℝ) < 2 by norm_num))).mp
      ((abs_nonneg _).trans (h 2 le_rfl))
  have hb (x : ℝ) (hx : 2 ≤ x) : |f x - log (log x)| ≤ |c| + C / log 2 := by
    calc
      _ = |c + (f x - log (log x) - c)| := by ring_nf
      _ ≤ |c| + C / log x := (abs_add_le ..).trans (add_le_add le_rfl (h x hx))
      _ ≤ _ := by gcongr
  have hO : (fun x ↦ f x - log (log x)) =O[atTop] fun _ ↦ (1 : ℝ) := by
    simpa only [isBigO_iff, eventually_atTop, norm_one, mul_one, norm_eq_abs] using
      (show ∃ c : ℝ, ∃ y : ℝ, ∀ x ≥ y, |f x - log (log x)| ≤ c from ⟨_, 2, hb⟩)
  exact ⟨hb, hO, (hO.trans_isLittleO one_isLittleO_log_log).isEquivalent⟩

theorem tendsto_sum_prime_div_sub_log_log :
    Tendsto (fun x : ℝ ↦ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - log (log x))
      atTop (𝓝 meisselMertensConstant) :=
  tendsto_sub_nhds_zero_iff.mp ((isLittleO_one_iff ℝ).mp E₂p.bound')

theorem sum_prime_div_isEquivalent :
    (fun x : ℝ ↦ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p) ~[atTop]
      (fun x ↦ log (log x)) :=
  (asymptotics_of_log_log_error (c := meisselMertensConstant)
    (fun _ hx ↦ (E₂p.eq_and_bound hx).2)).2.2

theorem sum_mangoldt_div_log_isEquivalent :
    (fun x : ℝ ↦ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / (d * log d)) ~[atTop]
      (fun x ↦ log (log x)) :=
  (asymptotics_of_log_log_error (c := logWeightConstant E₁Λ)
    (fun _ hx ↦ (E₂Λ.eq_and_bound hx).2)).2.2

end Mertens
