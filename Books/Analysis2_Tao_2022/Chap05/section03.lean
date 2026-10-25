module
public import ReasLib.Analysis.Fourier.AddCircle

@[expose] public section
section Chap05
section Section03

/- The exponential mode `x ↦ exp(2π i n x)` is continuous and `1`-periodic on `ℝ`. -/
#check (AddCircle.continuous_periodic_fourier_exp : ∀ n : ℤ,
  Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) ∧
    Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) 1)

/-- Definition 5.3.1 (Characters): for every integer `n`, define
`e_n ∈ C(ℝ/ℤ; ℂ)` by `e_n(x) = exp(2π i n x)`. -/
noncomputable def fourierCharacter (n : ℤ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  fourier (T := (1 : ℝ)) n

/-- Evaluation formula for the character `e_n`. -/
lemma fourierCharacter_apply (n : ℤ) (x : ℝ) :
    fourierCharacter n (x : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourierCharacter]
  convert (fourier_coe_apply (T := (1 : ℝ)) (n := n) (x := x)) using 1
  simp

/- Lemma 5.3.5 (Characters are an orthonormal system): the Fourier characters have
Kronecker-delta inner products and unit L² norms. -/
#check (orthonormal_fourier (T := (1 : ℝ)) :
  Orthonormal ℂ (fourierLp (T := (1 : ℝ)) (p := 2)))

/- Definition 5.3.2 (Trigonometric polynomials): a continuous function is a finite
linear combination of characters with frequencies in a bounded symmetric interval. -/
#check (IsTrigonometricPolynomial : C(AddCircle (1 : ℝ), ℂ) → Prop)

/-- Corollary 5.3.6: for a trigonometric polynomial
`f = ∑_{n=-N}^{N} c_n e_n`, the Fourier coefficient at each `n` in the support interval is
`c_n`, the coefficients outside that interval vanish, and
`‖f‖_2^2 = ∑_{n=-N}^{N} |c_n|^2`. -/
theorem trigonometricPolynomial_fourierCoefficients_and_normSq (N : ℕ) (c : ℤ → ℂ) :
    let f :=
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n => c n • fourierLp (T := (1 : ℝ)) (p := 2) n)
    (∀ n : ℤ,
      n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = c n) ∧
    (∀ n : ℤ,
      n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = 0) ∧
    ‖f‖ ^ (2 : ℕ) =
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => ‖c n‖ ^ (2 : ℕ)) := by
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f := Finset.sum s (fun n => c n • fourierLp (T := (1 : ℝ)) (p := 2) n)
  change
    (∀ n : ℤ, n ∈ s → inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = c n) ∧
    (∀ n : ℤ, n ∉ s → inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = 0) ∧
    ‖f‖ ^ (2 : ℕ) = Finset.sum s (fun n => ‖c n‖ ^ (2 : ℕ))
  constructor
  · intro n hn
    simpa [f] using (orthonormal_fourier (T := (1 : ℝ))).inner_right_sum c hn
  · constructor
    · intro n hn
      simpa [f] using (orthonormal_fourier (T := (1 : ℝ))).inner_right_sum_of_notMem s c hn
    · simpa [f] using (orthonormal_fourier (T := (1 : ℝ))).norm_sq_sum s c

/-- Definition 5.3.7 (Fourier transform): for `f ∈ C(ℝ/ℤ; ℂ)`, its Fourier transform is the
function `ℤ → ℂ` sending `n` to the `n`-th Fourier coefficient
`∫ x in (0 : ℝ)..1, f x * exp (-2π i n x)`. -/
noncomputable def fourierTransform (f : C(AddCircle (1 : ℝ), ℂ)) : ℤ → ℂ :=
  fourierCoeff f

/- For `f ∈ C(ℝ/ℤ; ℂ)`, the Fourier series term family is `n ↦ \hat f(n) e_n`. -/
#check (ContinuousMap.fourierSeriesTerm (T := (1 : ℝ)) :
  C(AddCircle (1 : ℝ), ℂ) → ℤ → C(AddCircle (1 : ℝ), ℂ))

/-- Definition 5.3.8 (Fourier inversion, Fourier series, and Plancherel formula):
for `f ∈ C(ℝ/ℤ; ℂ)`, the Fourier series is the formal family `n ↦ \hat f(n) e_n`; if `f`
is a trigonometric polynomial, then `f` equals a finite sum of these Fourier-series terms;
and in the same finite case one has the Parseval/Plancherel identity. -/
def fourierSeries_inversion_plancherel_onAddCircle
    (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
    (ContinuousMap.fourierSeriesTerm f =
      fun n : ℤ => (fourierTransform f n) • fourierCharacter n) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        f = Finset.sum s (fun n => ContinuousMap.fourierSeriesTerm f n)) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
          ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
          Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)))

/- Bridge `fourierTransform` to the `L²` inner product with Fourier modes. -/
#check (ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp (T := (1 : ℝ)) :
  ∀ (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ),
    fourierTransform f n =
      inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f))

/- If `f` is a trigonometric polynomial, then `f` equals a finite sum of its Fourier-series
terms (Fourier inversion in the finite case). -/
#check (IsTrigonometricPolynomial.fourier_inversion :
  ∀ (f : C(AddCircle (1 : ℝ), ℂ)), IsTrigonometricPolynomial f →
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      f = Finset.sum s (fun n => ContinuousMap.fourierSeriesTerm f n))

/- If `f` is a trigonometric polynomial, then the finite Parseval/Plancherel identity holds:
the `L²` norm identity on `AddCircle` equals a finite sum of squared Fourier coefficients. -/
#check (IsTrigonometricPolynomial.plancherel :
  ∀ (f : C(AddCircle (1 : ℝ), ℂ)), IsTrigonometricPolynomial f →
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
        ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
        Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)))

end Section03
end Chap05
