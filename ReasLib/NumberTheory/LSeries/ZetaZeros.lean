/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Zeta zeros and the open critical strip

The completed functional equation reflects every zero except the negative
even integers. Nonvanishing on the closed right half-plane then rules out
its reflection on or to the left of the imaginary axis.
-/

@[expose] public section

namespace riemannZeta

/-- The zero set includes the trivial zeros. -/
def zeroes : Set ℂ := {s : ℂ | riemannZeta s = 0}

variable {s : ℂ}

theorem re_lt_one_of_zero (hs : riemannZeta s = 0) : s.re < 1 :=
  lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hs

theorem ne_one_of_zero (hs : riemannZeta s = 0) : s ≠ 1 :=
  fun he ↦ riemannZeta_one_ne_zero (he ▸ hs)

theorem ne_zero_of_zero (hs : riemannZeta s = 0) : s ≠ 0 := by
  rintro rfl
  norm_num [riemannZeta_zero] at hs

/-- The usual product formula whenever the gamma factor is nonzero. -/
theorem completed_eq_mul_gamma (hg : Complex.Gammaℝ s ≠ 0) :
    completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
  have h0 : s ≠ 0 := fun h ↦ hg (Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simpa⟩)
  rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ hg]

/-- Reflect the value of zeta. The factor on the reflected side may vanish
at a trivial zero. -/
theorem one_sub_eq_mul_gamma_ratio (hg : Complex.Gammaℝ s ≠ 0) (h₁ : s ≠ 1) :
    riemannZeta (1 - s) = riemannZeta s * (Complex.Gammaℝ s / Complex.Gammaℝ (1 - s)) := by
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr h₁.symm), completedRiemannZeta_one_sub,
    completed_eq_mul_gamma hg, mul_div_assoc]

theorem completed_ne_zero_of_one_le_re (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hp := zero_lt_one.trans_le hs
  rw [completed_eq_mul_gamma (Complex.Gammaℝ_ne_zero_of_re_pos hp)]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (Complex.Gammaℝ_ne_zero_of_re_pos hp)

/-- Reflect a zero across the critical line using the completed zeta function.
The excluded points are precisely the possible poles of the gamma factor
at a zero of zeta. -/
theorem one_sub_eq_zero_of_not_trivial (hs : riemannZeta s = 0)
    (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta (1 - s) = 0 := by
  have hΓ : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨_ | n, hn⟩
    · exact ne_zero_of_zero hs (by simpa using hn)
    · exact ht ⟨n, by simpa [neg_mul] using hn⟩
  rw [one_sub_eq_mul_gamma_ratio hΓ (ne_one_of_zero hs), hs, zero_mul]

theorem re_mem_Ioo_of_zero_of_not_trivial (hs : riemannZeta s = 0)
    (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : s.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := re_lt_one_of_zero (one_sub_eq_zero_of_not_trivial hs ht)
  rw [Complex.sub_re, Complex.one_re] at h
  exact ⟨by linarith, re_lt_one_of_zero hs⟩

/-- The only zeros in the closed left half-plane are the negative even integers. -/
theorem eq_neg_even_iff_of_re_nonpos (hre : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  refine ⟨fun hs ↦ Classical.byContradiction fun h ↦
    (re_mem_Ioo_of_zero_of_not_trivial hs h).1.not_ge hre, ?_⟩
  rintro ⟨n, rfl⟩
  exact riemannZeta_neg_two_mul_nat_add_one n

theorem ne_zero_of_re_nonpos_of_im_ne_zero (hre : s.re ≤ 0) (him : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  rw [Ne, eq_neg_even_iff_of_re_nonpos hre]
  rintro ⟨n, rfl⟩
  simp at him

theorem re_mem_Ioo_of_zero_of_im_ne_zero (hs : riemannZeta s = 0) (hi : s.im ≠ 0) :
    s.re ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_not_ge fun h ↦ ne_zero_of_re_nonpos_of_im_ne_zero h hi hs,
    re_lt_one_of_zero hs⟩

/-- The segment between the first trivial zero and the origin, open at −2. -/
theorem ne_zero_of_neg_two_lt_re_of_re_nonpos (hlo : -2 < s.re) (hhi : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  rw [Ne, eq_neg_even_iff_of_re_nonpos hhi]
  rintro ⟨n, rfl⟩
  norm_num [Complex.mul_re] at hlo
  linarith [Nat.cast_nonneg (α := ℝ) n]

end riemannZeta

/-- It suffices to exclude zeros strictly to the right of the critical
line. The functional equation takes care of the other half of the strip. -/
theorem riemannHypothesis_iff_nonvanishing :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hs hz
    have ht : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hs.ne' (h s hz ht (riemannZeta.ne_one_of_zero hz))
  · intro h s hz ht _
    have hlo := riemannZeta.one_sub_eq_zero_of_not_trivial hz ht
    have h₁ : s.re ≤ 1 / 2 := le_of_not_gt (fun hs ↦ h s hs hz)
    have h₂ : (1 - s).re ≤ 1 / 2 := le_of_not_gt (fun hs ↦ h _ hs hlo)
    rw [Complex.sub_re, Complex.one_re] at h₂
    linarith
