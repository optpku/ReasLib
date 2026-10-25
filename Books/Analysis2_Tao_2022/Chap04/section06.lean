module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import ReasLib.Analysis.Complex.Partial
public import ReasLib.Analysis.Complex.Triangle
public import ReasLib.Algebra.Complex.Order

@[expose] public section

section Chap04
section Section06

/-- Definition 4.6.1 (Complex numbers): the set of complex numbers is
`{a + b i | a, b ∈ ℝ}`, where `i` is a symbol satisfying `i^2 = -1`.
In Lean, this is identified with the existing type `ℂ`. -/
abbrev complexNumbers : Type := ℂ

/- complexNumbers_exists_real_imag: every complex number can be written in the form
`a + b i` with `a b : ℝ`, using its real and imaginary parts. -/
#check (Complex.re_add_im : ∀ z : ℂ, (z.re : ℂ) + z.im * Complex.I = z)

/- helperForLemma_4_6_2_canonicalDecompositionExists: Helper for Lemma 4.6.2: every complex number admits a real-imaginary pair
representation `z = a + bi`. -/
#check (Complex.re_add_im : ∀ z : ℂ, (z.re : ℂ) + z.im * Complex.I = z)

/- helperForLemma_4_6_2_coordinatesFromRepresentation: Helper for Lemma 4.6.2: any representation `z = a + bi` must use
`a = Re(z)` and `b = Im(z)`. -/
#check (Equiv.eq_symm_apply Complex.equivRealProd : ∀ {p : ℝ × ℝ} {z : ℂ},
  z = Complex.equivRealProd.symm p ↔ Complex.equivRealProd z = p)

/- helperForLemma_4_6_2_uniqueDecompositionPair: Helper for Lemma 4.6.2: the pair `(Re z, Im z)` is the unique coefficient
pair in a decomposition `z = a + bi`. -/
#check (Equiv.eq_symm_apply Complex.equivRealProd : ∀ {p : ℝ × ℝ} {z : ℂ},
  z = Complex.equivRealProd.symm p ↔ Complex.equivRealProd z = p)

/- helperForLemma_4_6_2_iSquared: Helper for Lemma 4.6.2: the imaginary unit squares to `-1`. -/
#check (Complex.I_sq : Complex.I ^ 2 = (-1 : ℂ))

/- helperForLemma_4_6_2_negEqualsNegOneMul: Helper for Lemma 4.6.2: negation agrees with multiplication by `-1`. -/
#check (neg_one_mul : ∀ z : ℂ, (-1 : ℂ) * z = -z)

/-- Lemma 4.6.2: every `z : ℂ` has a unique decomposition `z = a + b i` with
`a, b : ℝ`; moreover `i^2 = -1` and `-z = (-1)z` for all `z : ℂ`. -/
theorem complex_unique_decomposition_i_sq_and_neg_mul :
    (∀ z : ℂ, ∃! p : ℝ × ℝ, z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∧
    Complex.I ^ 2 = (-1 : ℂ) ∧
    (∀ z : ℂ, -z = ((-1 : ℂ) * z)) := by
  constructor
  · intro z
    refine ⟨(z.re, z.im), (Complex.re_add_im z).symm, ?_⟩
    intro p hp
    have hpair : Complex.equivRealProd z = p :=
      (Complex.equivRealProd.eq_symm_apply).mp (by
        simpa only [Complex.equivRealProd_symm_apply] using hp)
    exact hpair.symm
  exact ⟨Complex.I_sq, fun z => (neg_one_mul z).symm⟩

/-- Definition 4.6.2 (Complex numbers): (i) a complex number is an ordered pair
`(a, b)` with `a, b ∈ ℝ`; (ii) equality is componentwise, i.e. `(a, b) = (c, d)`
iff `a = c` and `b = d`; (iii) the set of all such complex numbers is
`ℝ × ℝ`. -/
abbrev complexNumbersAsPairs : Type := ℝ × ℝ

/-- Componentwise addition on ordered pairs of real numbers. -/
abbrev complexPairAdd (z w : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (z.1 + w.1, z.2 + w.2)

/-- Componentwise negation on ordered pairs of real numbers. -/
abbrev complexPairNeg (z : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (-z.1, -z.2)

/-- The zero ordered pair `(0, 0)` in `ℝ × ℝ`. -/
abbrev complexPairZero : complexNumbersAsPairs := (0, 0)

/-- Definition 4.6.3 (Complex addition, negation, and zero): let `ℂ` be the set
of ordered pairs of real numbers. For `z = (a, b)` and `w = (c, d)`, define
`z + w := (a + c, b + d)`, `-z := (-a, -b)`, and `0_C := (0, 0)`. -/
def complexPairAddNegZeroData :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      (complexNumbersAsPairs → complexNumbersAsPairs) × complexNumbersAsPairs :=
  (complexPairAdd, complexPairNeg, complexPairZero)

/-- Lemma 4.6.1 (Addition on `ℂ` satisfies the abelian group axioms): for all
`z₁ z₂ z₃ : ℂ`, (i) `z₁ + z₂ = z₂ + z₁`, (ii) `(z₁ + z₂) + z₃ = z₁ + (z₂ + z₃)`,
(iii) `z₁ + 0 = 0 + z₁ = z₁`, and (iv) `z₁ + (-z₁) = (-z₁) + z₁ = 0`.
In particular, `(ℂ, +)` is an abelian group with identity element `0`. -/
theorem complex_addition_abelian_group_axioms :
    (∀ z₁ z₂ : ℂ, z₁ + z₂ = z₂ + z₁) ∧
    (∀ z₁ z₂ z₃ : ℂ, (z₁ + z₂) + z₃ = z₁ + (z₂ + z₃)) ∧
    (∀ z₁ : ℂ, z₁ + 0 = z₁ ∧ 0 + z₁ = z₁) ∧
    (∀ z₁ : ℂ, z₁ + (-z₁) = 0 ∧ (-z₁) + z₁ = 0) := by
  constructor
  · intro z₁ z₂
    simpa using add_comm z₁ z₂
  constructor
  · intro z₁ z₂ z₃
    simpa using add_assoc z₁ z₂ z₃
  constructor
  · intro z₁
    constructor
    · simpa using add_zero z₁
    · simpa using zero_add z₁
  · intro z₁
    constructor
    · simpa using add_right_neg z₁
    · simpa using add_left_neg z₁

/-- Definition 4.6.4 (Complex multiplication): for complex numbers viewed as
ordered pairs z = (a, b) and w = (c, d), their product is
zw = (ac - bd, ad + bc), and the complex multiplicative identity is
1_C = (1, 0). -/
def complexPairMulOneData :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      complexNumbersAsPairs :=
  (fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1), (1, 0))

/- Definition 4.6.5 (Embedding of real numbers into complex numbers): define
`ι : ℝ → ℂ` by identifying `x : ℝ` with `(x, 0)` in `ℂ`. -/
#check (Complex.ofReal : ℝ → ℂ)

/-- The embedding of real numbers into complex numbers preserves equality,
addition, negation, and multiplication. -/
theorem realToComplexEmbedding_respects_operations :
    (∀ x y : ℝ, x = y ↔ Complex.ofReal x = Complex.ofReal y) ∧
    (∀ x₁ x₂ : ℝ,
      Complex.ofReal (x₁ + x₂) =
        Complex.ofReal x₁ + Complex.ofReal x₂) ∧
    (∀ x : ℝ, Complex.ofReal (-x) = -Complex.ofReal x) ∧
    (∀ x₁ x₂ : ℝ,
      Complex.ofReal (x₁ * x₂) =
        Complex.ofReal x₁ * Complex.ofReal x₂) := by
  constructor
  · intro x y
    simpa only [Complex.ofReal_inj, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  constructor
  · intro x₁ x₂
    simpa only [Complex.ofReal_inj, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  constructor
  · intro x
    simpa only [Complex.ofReal_inj, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  · intro x₁ x₂
    simpa only [Complex.ofReal_inj, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]

/- Definition 4.6.6 (Imaginary unit): the imaginary unit is the complex number
`i ∈ ℂ` defined by `i := (0, 1)`. -/
#check (Complex.I : ℂ)

/-- A complex number is real when its imaginary part vanishes. -/
def IsRealComplex (z : ℂ) : Prop :=
  z.im = 0

/-- A complex number is purely imaginary when its real part vanishes. -/
def IsPurelyImaginaryComplex (z : ℂ) : Prop :=
  z.re = 0

/-- Definition 4.6.7 (Real and imaginary parts; complex conjugate): for `z : ℂ`,
`z = Re(z) + i Im(z)`, a number is real iff `Im(z) = 0`, a number is purely
imaginary iff `Re(z) = 0`, and the complex conjugate is
`conj z = Re(z) - i Im(z)`. -/
theorem complex_real_imaginary_parts_and_conjugate (z : ℂ) :
    z = (z.re : ℂ) + Complex.I * (z.im : ℂ) ∧
    (IsRealComplex z ↔ z.im = 0) ∧
    (IsPurelyImaginaryComplex z ↔ z.re = 0) ∧
    star z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
  constructor
  · simpa [mul_comm] using (Complex.re_add_im z).symm
  constructor
  · simp [IsRealComplex]
  constructor
  · simp [IsPurelyImaginaryComplex]
  · simpa [sub_eq_add_neg, mul_comm] using (Complex.re_add_im (star z)).symm

/- helperForProposition_4_6_2_re_eq_add_star: Helper for Proposition 4.6.2: `Re(z)` equals `(z + \bar z)/2` written with
`star`. -/
#check (Complex.re_eq_add_conj : ∀ z : ℂ, (z.re : ℂ) = (z + star z) / (2 : ℂ))

/- helperForProposition_4_6_2_im_eq_sub_star: Helper for Proposition 4.6.2: `Im(z)` equals `(z - \bar z)/(2i)` written
with `star`. -/
#check (Complex.im_eq_sub_conj : ∀ z : ℂ, (z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I))

/-- Proposition 4.6.2: for every complex number `z ∈ ℂ`,
`Re(z) = (z + \overline{z}) / 2` and `Im(z) = (z - \overline{z}) / (2i)`. -/
theorem complex_re_and_im_eq_conjugate_formulas (z : ℂ) :
    ((z.re : ℂ) = (z + star z) / (2 : ℂ)) ∧
    ((z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I)) := by
  exact ⟨Complex.re_eq_add_conj z, Complex.im_eq_sub_conj z⟩

/- helperForLemma_4_6_3_conj_involutive: Helper for Lemma 4.6.3: complex conjugation is involutive. -/
#check (star_star : ∀ z : ℂ, star (star z) = z)

/- helperForLemma_4_6_3_conj_eq_iff_eq: Helper for Lemma 4.6.3: complex conjugation is injective. -/
#check (star_inj : ∀ {z w : ℂ}, star z = star w ↔ z = w)

/- helperForLemma_4_6_3_conj_fixed_iff_isReal: Helper for Lemma 4.6.3: fixed points of conjugation are exactly the real
complex numbers. -/
#check (Complex.conj_eq_iff_im : ∀ {z : ℂ}, star z = z ↔ IsRealComplex z)

/-- Lemma 4.6.3 (Complex conjugation is an involution): for `z w : ℂ`,
complex conjugation satisfies
`
  \overline{z + w} = \bar z + \bar w,
  \overline{-z} = -\bar z,
  \overline{z w} = \bar z \, \bar w,
  \overline{\bar z} = z,
`
and moreover `\bar z = \bar w` iff `z = w`, while `\bar z = z` iff `z` is real. -/

theorem complex_conjugation_involution (z w : ℂ) :
    star (z + w) = star z + star w ∧
    star (-z) = -star z ∧
    star (z * w) = star z * star w ∧
    star (star z) = z ∧
    (star z = star w ↔ z = w) ∧
    (star z = z ↔ IsRealComplex z) := by
  refine ⟨(starRingEnd ℂ).map_add z w, (starRingEnd ℂ).map_neg z,
    (starRingEnd ℂ).map_mul z w, star_star z, star_inj, ?_⟩
  exact Complex.conj_eq_iff_im

/-- Definition 4.6.8 (Complex absolute value): for `z = a + bi` with
`a b : ℝ`, the complex absolute value is the nonnegative real number
`|z| = sqrt (a^2 + b^2) = (a^2 + b^2)^(1/2)`. In Lean this is represented by
the complex norm `‖z‖`. -/
noncomputable abbrev complexAbsoluteValue (z : ℂ) : ℝ :=
  ‖z‖

/- Lemma 4.6.4: for every `z ∈ ℂ`, the complex absolute value `|z|` is a
non-negative real number. -/
#check (norm_nonneg : ∀ z : ℂ, 0 ≤ complexAbsoluteValue z)

/- Lemma 4.6.5: for every `z ∈ ℂ`, we have `|z| = 0` if and only if `z = 0`. -/
#check (norm_eq_zero : ∀ {z : ℂ}, complexAbsoluteValue z = 0 ↔ z = 0)

/- helperForLemma_4_6_6_mulConj_eq_normSqCast: Helper for Lemma 4.6.6: `z * conjugate(z)` is the real scalar
`Complex.normSq z`, viewed in `ℂ`. -/
#check (Complex.mul_conj : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ))

/- helperForLemma_4_6_6_sqrt_absSq_eq_absValue: Helper for Lemma 4.6.6: `√(|z|^2) = |z|`. -/
#check (Real.sqrt_sq : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt (x ^ 2) = x)

/-- Lemma 4.6.6: for every `z ∈ ℂ`, we have `z * \overline{z} = |z|^2`.
In particular, `|z| = sqrt (z * \overline{z})`, interpreted in Lean as
`|z| = sqrt ((z * \overline{z}).re)`. -/
theorem complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt (z : ℂ) :
    z * star z = ((complexAbsoluteValue z) ^ 2 : ℂ) ∧
    complexAbsoluteValue z = Real.sqrt ((z * star z).re) := by
  constructor
  · exact Complex.mul_conj' z
  · rw [show z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj z,
      Complex.ofReal_re]
    exact Complex.norm_def z

/- Lemma 4.6.7: for all `z, w ∈ ℂ`, the complex absolute value is
multiplicative: `|zw| = |z| |w|`. -/
#check (norm_mul : ∀ z w : ℂ,
  complexAbsoluteValue (z * w) = complexAbsoluteValue z * complexAbsoluteValue w)

/- Lemma 4.6.8: for every `z ∈ ℂ`, the complex absolute value is invariant
under complex conjugation: `|\overline{z}| = |z|`. -/
#check (norm_star : ∀ z : ℂ, complexAbsoluteValue (star z) = complexAbsoluteValue z)

/-- Proposition 4.6.3: if `z, w ∈ ℂ` and `w ≠ 0`, then
`|z / w| = |z| / |w|`. -/
theorem complexAbsoluteValue_div_of_ne_zero (z w : ℂ) :
    w ≠ 0 → complexAbsoluteValue (z / w) = complexAbsoluteValue z / complexAbsoluteValue w := by
  intro _
  simpa [complexAbsoluteValue] using (norm_div z w)

/-- Definition 4.6.9 (Complex reciprocal and quotient): for `z : ℂ`, the
reciprocal is undefined at `0` and is `|z|^{-2} \overline{z}` otherwise; for
`z w : ℂ`, the quotient `z / w` is defined when `w ≠ 0` by `z * w^{-1}`. -/
noncomputable def complexReciprocalQuotientPartialData :
    (ℂ → Option ℂ) × (ℂ → ℂ → Option ℂ) :=
  (Complex.reciprocalPartial, Complex.quotientPartial)

/- complexReciprocalPartial: Partial complex reciprocal: undefined at `0`, and otherwise given by
`|z|^{-2} \overline{z}`. -/
#check (Complex.reciprocalPartial : ℂ → Option ℂ)

/- complexQuotientPartial: Partial complex quotient: for `z w : ℂ`, this is defined by mapping
`w` to its partial reciprocal and multiplying by `z`. -/
#check (Complex.quotientPartial : ℂ → ℂ → Option ℂ)

/-- Definition 4.6.10 (Complex exponential): for each `z ∈ ℂ`, the complex
exponential is defined by the power series
`exp(z) = ∑' n : ℕ, z^n / n!`. -/
noncomputable def complexExponential (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ)

/-- The factorial power series defining the complex exponential equals the canonical exponential. -/
theorem complexExponential_eq_exp (z : ℂ) : complexExponential z = Complex.exp z := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rfl

/- Theorem 4.6.1: for all `z, w ∈ ℂ`, one has
`exp(z + w) = exp(z) exp(w)`. -/
#check (Complex.exp_add : ∀ z w : ℂ, Complex.exp (z + w) = Complex.exp z * Complex.exp w)

/- Proposition 4.6.1: for every `z ∈ ℂ`, the complex exponential commutes with
complex conjugation, i.e. `exp(conj z) = conj (exp z)`. -/
#check (Complex.exp_conj : ∀ z : ℂ, Complex.exp (star z) = star (Complex.exp z))

/- helperForLemma_4_6_9_absRe_le_complexAbs: Helper for Lemma 4.6.9: the absolute value of the real part is bounded by
the complex absolute value. -/
#check (Complex.abs_re_le_norm : ∀ z : ℂ, |z.re| ≤ complexAbsoluteValue z)

/- helperForLemma_4_6_9_negComplexAbs_le_re: Helper for Lemma 4.6.9: the real part is bounded below by the negated
complex absolute value. -/
#check (Complex.re_le_norm : ∀ z : ℂ, z.re ≤ complexAbsoluteValue z)

/- helperForLemma_4_6_9_re_le_complexAbs: Helper for Lemma 4.6.9: the real part is bounded above by the complex
absolute value. -/
#check (Complex.re_le_norm : ∀ z : ℂ, z.re ≤ complexAbsoluteValue z)

/-- Lemma 4.6.9: for every complex number `z`, its real part is bounded by its
complex absolute value: `-|z| ≤ Re(z) ≤ |z|`. -/
theorem realPart_le_complexAbsoluteValue (z : ℂ) :
    -complexAbsoluteValue z ≤ z.re ∧ z.re ≤ complexAbsoluteValue z := by
  exact abs_le.mp (Complex.abs_re_le_norm z)

/- helperForLemma_4_6_10_absIm_le_complexAbs: Helper for Lemma 4.6.10: the absolute value of the imaginary part is bounded
by the complex absolute value. -/
#check (Complex.abs_im_le_norm : ∀ z : ℂ, |z.im| ≤ complexAbsoluteValue z)

/- helperForLemma_4_6_10_negComplexAbs_le_im: Helper for Lemma 4.6.10: the imaginary part is bounded below by the negated
complex absolute value. -/
#check (Complex.im_le_norm : ∀ z : ℂ, z.im ≤ complexAbsoluteValue z)

/- helperForLemma_4_6_10_im_le_complexAbs: Helper for Lemma 4.6.10: the imaginary part is bounded above by the complex
absolute value. -/
#check (Complex.im_le_norm : ∀ z : ℂ, z.im ≤ complexAbsoluteValue z)

/-- Lemma 4.6.10: for every `z ∈ ℂ`, the imaginary part is bounded by the complex
absolute value: `-|z| ≤ Im(z) ≤ |z|`. -/
lemma imagPart_le_complexAbsoluteValue (z : ℂ) :
    -complexAbsoluteValue z ≤ z.im ∧ z.im ≤ complexAbsoluteValue z := by
  exact abs_le.mp (Complex.abs_im_le_norm z)

/- Lemma 4.6.11: for every `z ∈ ℂ`, the complex absolute value is bounded by
the sum of the absolute values of its real and imaginary parts:
`|z| ≤ |Re(z)| + |Im(z)|`. -/
#check (Complex.norm_le_abs_re_add_abs_im : ∀ z : ℂ, complexAbsoluteValue z ≤ |z.re| + |z.im|)

/- Lemma 4.6.12: for all `z, w ∈ ℂ`, the complex absolute value satisfies the
triangle inequality `|z + w| ≤ |z| + |w|`. -/
#check (norm_add_le : ∀ z w : ℂ,
  complexAbsoluteValue (z + w) ≤ complexAbsoluteValue z + complexAbsoluteValue w)

/- helperForProposition_4_6_4_normEq_iff_sameRay: Helper for Proposition 4.6.4: equality in the triangle inequality for complex
norm is equivalent to the two numbers lying on the same real ray. -/
#check (sameRay_iff_norm_add : ∀ {z w : ℂ},
  SameRay ℝ z w ↔ complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w)

/- helperForProposition_4_6_4_sameRay_to_existsPosMul: Helper for Proposition 4.6.4: two nonzero complex numbers on the same real
ray differ by multiplication by a positive real scalar. -/
#check (SameRay.exists_pos_right : ∀ {z w : ℂ}, SameRay ℝ z w →
  z ≠ 0 → w ≠ 0 → ∃ c : ℝ, 0 < c ∧ z = c • w)

/- Proposition 4.6.4: for nonzero complex numbers `z` and `w`,
`|z + w| = |z| + |w|` if and only if there exists a real number `c > 0`
such that `z = c w`. -/
#check (Complex.norm_add_eq_iff_exists_pos_real_mul : ∀ (z w : ℂ), z ≠ 0 → w ≠ 0 →
  (complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w ↔
    ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w))

/- Proposition 4.6.5: there does not exist a partition of `ℂ` into positive,
negative, and zero classes such that for every `z, w : ℂ`: (i) exactly one of
`Pos z`, `Neg z`, or `z = 0` holds, (ii) positivity/negativity are exchanged by
negation, (iii) positive numbers are closed under addition, and
(iv) positive numbers are closed under multiplication. -/
#check (Complex.not_exists_positive_negative_zero_partition :
  ¬ ∃ Pos Neg : ℂ → Prop,
    (∀ z : ℂ,
      (Pos z ∨ Neg z ∨ z = 0) ∧
        ¬ (Pos z ∧ Neg z) ∧ ¬ (Pos z ∧ z = 0) ∧ ¬ (Neg z ∧ z = 0)) ∧
    (∀ z : ℂ, Pos z → Neg (-z)) ∧
    (∀ z : ℂ, Neg z → Pos (-z)) ∧
    (∀ z w : ℂ, Pos z → Pos w → Pos (z + w)) ∧
    (∀ z w : ℂ, Pos z → Pos w → Pos (z * w)))

/-- Lemma 4.6.13: with `d(z,w) = |z - w|` on `ℂ`, this gives the usual metric on
`ℂ`; moreover, a sequence `z_n` converges to `z` in this metric iff both real
and imaginary parts converge, i.e. `Re(z_n) → Re(z)` and `Im(z_n) → Im(z)`. -/
lemma complex_tendsto_iff_re_im_tendsto (zSeq : ℕ → ℂ) (z : ℂ) :
    let d : ℂ → ℂ → ℝ := fun z₁ z₂ => ‖z₁ - z₂‖;
      ((∀ z₁ z₂ : ℂ, 0 ≤ d z₁ z₂) ∧
        (∀ z₁ z₂ : ℂ, d z₁ z₂ = 0 ↔ z₁ = z₂) ∧
        (∀ z₁ z₂ : ℂ, d z₁ z₂ = d z₂ z₁) ∧
        (∀ z₁ z₂ z₃ : ℂ, d z₁ z₃ ≤ d z₁ z₂ + d z₂ z₃)) ∧
        ((∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (zSeq n) z < ε) ↔
          Filter.Tendsto (fun n => (zSeq n).re) Filter.atTop (nhds z.re) ∧
            Filter.Tendsto (fun n => (zSeq n).im) Filter.atTop (nhds z.im)) := by
  dsimp
  constructor
  · constructor
    · intro z₁ z₂
      exact norm_nonneg (z₁ - z₂)
    · constructor
      · intro z₁ z₂
        constructor
        · intro h
          exact sub_eq_zero.mp (norm_eq_zero.mp h)
        · intro h
          simp [h]
      · constructor
        · intro z₁ z₂
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (norm_sub_rev z₁ z₂)
        · intro z₁ z₂ z₃
          simpa [dist_eq_norm] using (dist_triangle z₁ z₂ z₃)
  · constructor
    · intro h
      have hz : Filter.Tendsto zSeq Filter.atTop (nhds z) :=
        Metric.tendsto_atTop.2 (by simpa [dist_eq_norm] using h)
      constructor
      · exact (Complex.continuous_re.tendsto z).comp hz
      · exact (Complex.continuous_im.tendsto z).comp hz
    · intro h
      rcases h with ⟨hre, him⟩
      have hpair : Filter.Tendsto (fun n => ((zSeq n).re, (zSeq n).im))
          Filter.atTop (nhds (z.re, z.im)) := by
        simpa [nhds_prod_eq] using hre.prodMk him
      have hsymm : Filter.Tendsto (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm p)
          (nhds (z.re, z.im)) (nhds (Complex.equivRealProdCLM.symm (z.re, z.im))) :=
        (Complex.equivRealProdCLM.symm.continuous.tendsto (z.re, z.im))
      have hz : Filter.Tendsto (fun n => Complex.equivRealProdCLM.symm ((zSeq n).re, (zSeq n).im))
          Filter.atTop (nhds (Complex.equivRealProdCLM.symm (z.re, z.im))) :=
        hsymm.comp hpair
      have hz' : Filter.Tendsto zSeq Filter.atTop (nhds z) := by
        simpa [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hz
      simpa [dist_eq_norm] using Metric.tendsto_atTop.1 hz'

/- helperForLemma_4_6_14_star_tendsto: Helper for Lemma 4.6.14: conjugation preserves sequence limits in `ℂ`. -/
#check (Filter.Tendsto.star : ∀ {zSeq : ℕ → ℂ} {z : ℂ},
  Filter.Tendsto zSeq Filter.atTop (nhds z) →
    Filter.Tendsto (fun n => star (zSeq n)) Filter.atTop (nhds (star z)))

/-- Lemma 4.6.14 (Complex limit laws): if `zₙ → z` and `wₙ → w` in `ℂ`, then
`zₙ + wₙ → z + w`, `zₙ - wₙ → z - w`, `c zₙ → c z`, `zₙ wₙ → z w`, and
`conj zₙ → conj z`; moreover, if `wₙ ≠ 0` for all `n` and `w ≠ 0`, then
`zₙ / wₙ → z / w`. -/
lemma complex_limit_laws (zSeq wSeq : ℕ → ℂ) (z w c : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    Filter.Tendsto (fun n => zSeq n + wSeq n) Filter.atTop (nhds (z + w)) ∧
    Filter.Tendsto (fun n => zSeq n - wSeq n) Filter.atTop (nhds (z - w)) ∧
    Filter.Tendsto (fun n => c * zSeq n) Filter.atTop (nhds (c * z)) ∧
    Filter.Tendsto (fun n => zSeq n * wSeq n) Filter.atTop (nhds (z * w)) ∧
    Filter.Tendsto (fun n => star (zSeq n)) Filter.atTop (nhds (star z)) ∧
    ((∀ n : ℕ, wSeq n ≠ 0) → w ≠ 0 →
      Filter.Tendsto (fun n => zSeq n / wSeq n) Filter.atTop (nhds (z / w))) := by
  refine ⟨hz.add hw, hz.sub hw, hz.const_mul c, hz.mul hw, hz.star, ?_⟩
  intro _ hw0
  exact hz.div hw hw0

end Section06
end Chap04
