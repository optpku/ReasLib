/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.ExplicitBounds.PrimeError
import ReasLib.Analysis.SpecialFunctions.Exponential

/-!
# Extended prime-counting Table 4 (Fiori, Kadiri and Swidinsky)

Each cell of the ancillary table (arXiv 2206.12557, anc/PrimeCountingTables.pdf)
encloses √(log x) on a logarithmic interval. A single check covers all powers
B = k/(2m), including half-integer and quarter powers. The exponential bound uses
the order-three Padé approximation after splitting the argument into 64 parts.
-/

namespace FKS2.PrimeCounting

open Real

/-- One interval of the prime-counting table. -/
structure Cell where
  /-- Left endpoint of the cell in log space. -/
  b : ℕ
  /-- Right endpoint of the cell in log space. -/
  b' : ℕ
  /-- Table value `ε_{π,num}(e^b)`. -/
  eps : ℚ
  /-- Rational lower enclosure of `√b`. -/
  slo : ℚ
  /-- Rational upper enclosure of `√b'`. -/
  shi : ℚ
  deriving Repr, DecidableEq

/-- A row with exponent k/(2m); the power m clears fractional powers of the square root. -/
structure Curve where
  /-- Positive integer multiplier used to clear the fractional exponent. -/
  m : ℕ
  /-- Exponent of the square root after taking the m-th power. -/
  k : ℕ
  /-- Upper bound for m C/(64 √R). -/
  rate : ℚ
  /-- Upper bound for R^(mB). -/
  scale : ℚ
  /-- Lower bound for A. -/
  factor : ℚ

/-- The rational diagonal Padé approximant of order three. -/
def pade (t : ℚ) : ℚ :=
  (120 + 60*t + 12*t^2 + t^3) / (120 - 60*t + 12*t^2 - t^3)

/-- Enclose the square root, then compare the upper exponential endpoint
with the lower polynomial endpoint using only exact rational arithmetic. -/
def Curve.check (p : Curve) (c : Cell) : Bool :=
  decide (0 < c.eps) && decide (0 ≤ c.slo) && decide (c.slo ≤ c.shi) &&
  decide (c.slo^2 ≤ (c.b : ℚ)) && decide ((c.b' : ℚ) ≤ c.shi^2) &&
  decide (p.rate*c.shi ≤ 3) &&
  decide (pade (p.rate*c.shi)^64 * c.eps^p.m * p.scale ≤ p.factor^p.m * c.slo^p.k)

/-- The curve in Corollary 22, with A = 9.2211, C = 0.8476 and R = 1. -/
def corollary22 : Curve := ⟨1, 3, 2119 / 160000, 1, 92211 / 10000⟩

/-- The rational coefficients enclose a curve after raising it to the m-th power.
For m = 1 this includes half-integer powers. Taking m = 2 covers quarter powers. -/
structure Curve.Encloses (p : Curve) (A B C R : ℝ) : Prop where
  m_ne : p.m ≠ 0
  exponent : p.k = 2 * (B * (p.m : ℝ))
  radius_pos : 0 < R
  factor_nonneg : 0 ≤ p.factor
  factor_le : p.factor ≤ A
  rate_nonneg : 0 ≤ p.rate
  rate_le : p.m * (C / √R) ≤ (64 : ℕ) * (p.rate : ℝ)
  scale_le : R ^ (B * (p.m : ℝ)) ≤ (p.scale : ℝ)

/-- A successful check certifies the entire real interval of a cell. -/
theorem Curve.Encloses.eps_le {p : Curve} {A B C R : ℝ} (h : p.Encloses A B C R)
    {c : Cell} (hc : p.check c = true) {x : ℝ}
    (hx : x ∈ Set.Icc (exp (c.b : ℝ)) (exp (c.b' : ℝ))) :
    (c.eps : ℝ) ≤ PrimeError.admissible A B C R x := by
  simp only [Curve.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨heps, h0⟩, hlohi⟩, hlo⟩, hhi⟩, h3⟩, hbound⟩ := hc
  have hxp := (exp_pos _).trans_le hx.1
  have hxl := (le_log_iff_exp_le hxp).mpr hx.1
  have hxu := (log_le_iff_le_exp hxp).mpr hx.2
  have hlog := (Nat.cast_nonneg c.b).trans hxl
  let s := √(log x)
  have h0' : (0 : ℝ) ≤ c.slo := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ c.shi := by exact_mod_cast h0.trans hlohi
  have hsl : (c.slo : ℝ) ≤ s := by
    apply (le_sqrt h0' hlog).mpr
    exact le_trans (by exact_mod_cast hlo : (c.slo : ℝ) ^ 2 ≤ c.b) hxl
  have hsu : s ≤ c.shi := (sqrt_le_iff.mpr ⟨h1', hxu.trans (by exact_mod_cast hhi)⟩)
  have hrate : (0 : ℝ) ≤ p.rate := by exact_mod_cast h.rate_nonneg
  have ht : (p.rate : ℝ) * c.shi ≤ 3 := by exact_mod_cast h3
  have hs : 0 ≤ s := sqrt_nonneg _
  have he : exp (p.m * (C / √R * s)) ≤ (pade (p.rate * c.shi) : ℝ)^64 := by
    unfold pade
    push_cast
    refine exp_le_pade_pow 64 ?_ (mul_nonneg hrate h1') ht
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul h.rate_le hsu hs (by positivity)
  have hr := h.radius_pos
  have hA : (0 : ℝ) ≤ p.factor := by exact_mod_cast h.factor_nonneg
  have hep : 0 < (c.eps : ℝ) := by exact_mod_cast heps
  have hR := rpow_pos_of_pos hr (B * p.m)
  have hcmp : exp (p.m * (C / √R * s)) * (c.eps : ℝ)^p.m * R^(B * p.m) ≤
      A^p.m * s^p.k := calc
    _ ≤ (pade (p.rate*c.shi) : ℝ)^64 * (c.eps : ℝ)^p.m * p.scale := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) h.scale_le
        hR.le (by positivity)
    _ ≤ (p.factor : ℝ)^p.m * (c.slo : ℝ)^p.k := by exact_mod_cast hbound
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hA h.factor_le _)
      (pow_le_pow_left₀ h0' hsl _) (by positivity) (pow_nonneg (hA.trans h.factor_le) _)
  have hsqrt : (log x / R)^((1 : ℝ)/2) = s / √R := by
    rw [← sqrt_eq_rpow, sqrt_div hlog]
  have hpow : ((log x / R)^B) ^ p.m = s^p.k / R^(B * p.m) := by
    rw [← rpow_natCast ((log x / R)^B) p.m, ← rpow_mul (by positivity),
      div_rpow hlog hr.le]
    unfold s
    rw [sqrt_eq_rpow, ← rpow_natCast _ p.k, ← rpow_mul hlog,
      show (1:ℝ)/2 * (p.k : ℝ) = B * p.m by rw [h.exponent]; ring]
  have hAnn := hA.trans h.factor_le
  unfold PrimeError.admissible
  apply le_of_pow_le_pow_left₀ h.m_ne (by positivity)
  rw [mul_pow, mul_pow, hpow, hsqrt, ← exp_nat_mul, neg_mul, mul_neg, exp_neg,
    ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ (exp_pos _), le_div_iff₀ hR,
    show C * (s / √R) = C / √R * s by ring, mul_comm _ (exp _)]
  exact hcmp

/-- A row error hypothesis plus a successful check yields the admissible bound for any error function. -/
theorem Curve.Encloses.le {E : ℝ → ℝ} {p : Curve} {A B C R : ℝ} (h : p.Encloses A B C R)
    {c : Cell} (hc : p.check c = true) (hrow : PrimeError.NumericalBound E (c.eps : ℝ) (exp (c.b : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (exp (c.b : ℝ)) (exp (c.b' : ℝ))) :
    E x ≤ PrimeError.admissible A B C R x := (hrow x hx.1).trans (h.eps_le hc hx)

theorem corollary22_encloses : corollary22.Encloses 9.2211 (3/2) 0.8476 1 := by
  constructor <;> norm_num [corollary22]

/-- Check all endpoint matches as well as the analytic estimate on each cell. -/
def Curve.checkRange (p : Curve) : List Cell → ℕ → ℕ → Bool
  | [], a, b => decide (a = b)
  | c :: cs, a, b =>
      decide (a = c.b) && decide (c.b < c.b') && p.check c && p.checkRange cs c.b' b

theorem Curve.checkRange_append {p : Curve} {a b d : ℕ} {l r : List Cell}
    (hl : p.checkRange l a b = true) (hr : p.checkRange r b d = true) :
    p.checkRange (l ++ r) a d = true := by
  induction l generalizing a with
  | nil =>
    simp only [checkRange, decide_eq_true_eq] at hl
    simpa only [List.nil_append, hl] using hr
  | cons c cs ih =>
    simp only [checkRange, Bool.and_eq_true] at hl
    simp only [List.cons_append, checkRange, Bool.and_eq_true]
    exact ⟨hl.1, ih hl.2⟩

theorem Curve.cover {p : Curve} {a b : ℕ} {cs : List Cell}
    (h : p.checkRange cs a b = true) (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc (exp (a : ℝ)) (exp (b : ℝ))) :
    ∃ c ∈ cs, p.check c = true ∧ x ∈ Set.Icc (exp (c.b : ℝ)) (exp (c.b' : ℝ)) := by
  induction cs generalizing a with
  | nil => simp [checkRange, hab.ne] at h
  | cons c cs ih =>
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, _⟩, hc⟩, hs⟩ := h
    rcases le_or_gt x (exp c.b') with he | he
    · exact ⟨c, List.mem_cons_self, hc, hx.1, he⟩
    have hb : c.b' < b := by exact_mod_cast exp_lt_exp.mp (he.trans_le hx.2)
    obtain ⟨d, hd, hp⟩ := ih hs hb ⟨he.le, hx.2⟩
    exact ⟨d, List.mem_cons_of_mem c hd, hp⟩

/-- A complete verified range converts the supplied row bounds to a continuous estimate. -/
theorem Curve.Encloses.le_on_range {E : ℝ → ℝ} {p : Curve} {A B C R : ℝ} (h : p.Encloses A B C R)
    {a b : ℕ} {cs : List Cell} (hc : p.checkRange cs a b = true) (hab : a < b)
    (hrows : ∀ c ∈ cs, PrimeError.NumericalBound E (c.eps : ℝ) (exp (c.b : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (exp (a : ℝ)) (exp (b : ℝ))) :
    E x ≤ PrimeError.admissible A B C R x := by
  obtain ⟨c, hmem, hcheck, hx⟩ := p.cover hc hab hx
  exact h.le hcheck (hrows c hmem) hx

end FKS2.PrimeCounting
