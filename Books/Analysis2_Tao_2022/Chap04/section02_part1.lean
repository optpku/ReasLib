module

public import ReasLib.Analysis.Analytic.Subtype
public import ReasLib.Analysis.SpecialFunctions.Pow

@[expose] public section

section Chap04
section Section02

/- Definition 4.2.1 (Real analytic at a point): let `E ⊆ ℝ`, `f : E → ℝ`, and `a ∈ E` be an interior point of `E`. The function `f` is real analytic at `a` if there exist `r > 0` and coefficients `c : ℕ → ℝ` such that `(a-r, a+r) ⊆ E`, the power series `∑ c n (x-a)^n` converges for every `x ∈ (a-r, a+r)` (encoding radius of convergence at least `r`), and `f x` equals that series on `(a-r, a+r)`. -/
#check (IsRealAnalyticAt : ∀ (E : Set ℝ) (f : E → ℝ) (a : E),
    Prop)

/- A function on `E` is real analytic on `E` when `E` is open and the function is real analytic at each point of `E`. -/
#check (IsRealAnalyticOn : ∀ (E : Set ℝ) (f : E → ℝ),
    Prop)

/-- A set of real numbers has no isolated points if every `x ∈ E` is a limit point of `E`. -/
def HasNoIsolatedPoints (E : Set ℝ) : Prop :=
  ∀ x ∈ E, x ∈ closure (E \ {x})

/- Canonical extension of `f : E → ℝ` to `ℝ`, taking value `0` off `E`. -/
#check (SubtypeExtension : ∀ (E : Set ℝ) (f : E → ℝ),
    ℝ → ℝ)

/- The first derivative `f' : E → ℝ`, defined by the within-set derivative on `E`. -/
#check (FirstDerivativeSub : ∀ (E : Set ℝ) (f : E → ℝ),
    E → ℝ)

/- Iterated derivatives on `E`: `f^(0)=f` and `f^(n+1)` is the first derivative of `f^(n)`. -/
#check (IteratedDerivativeSub : ∀ (E : Set ℝ) (f : E → ℝ),
    ℕ → E → ℝ)

/- A function `f : E → ℝ` is once differentiable on `E` when it is differentiable within `E` at every point of `E`. -/
#check (IsOnceDifferentiableSub : ∀ (E : Set ℝ) (f : E → ℝ),
    Prop)

/- Definition 4.2.2 (`k`-times differentiability on a set).

(i) once differentiable means differentiable at every point of `E`;
(ii) for `k ≥ 2`, `k`-times differentiable is defined recursively via the derivative;
(iii) iterated derivatives are `f^(0)=f`, `f^(1)=f'`, `f^(k)=((f^(k-1))')`;
(iv) infinitely differentiable (smooth) means `k`-times differentiable for every `k ≥ 0`.

The standing hypothesis that every point of `E` is a limit point of `E` is recorded by
`HasNoIsolatedPoints E` as part of the definition.
-/
#check (IsKTimesDifferentiableSub : ∀ (E : Set ℝ) (f : E → ℝ),
    ℕ → Prop)

/- A function on `E` is smooth when it is `k`-times differentiable for every `k : ℕ`. -/
#check (IsSmoothSub : ∀ (E : Set ℝ) (f : E → ℝ),
    Prop)

/- The function `x ↦ |x|^3` on `ℝ`. -/
#check (Real.absCube : ℝ → ℝ)

/- Helper for Proposition 4.2.1: rewrite `absCube` using real powers. 
The historical declaration `helperForProposition_4_2_1_absCube_eq_absRpowThree` is private as
`Real.absCube_eq_absRpowThree` in `ReasLib/Analysis/SpecialFunctions/Pow.lean`.
-/

/- Helper for Proposition 4.2.1: derivative formula for `x ↦ |x|^3`. -/
#check (Real.hasDerivAt_absCube : ∀ (x : ℝ),
    HasDerivAt Real.absCube (3 * x * |x|) x)

/- Helper for Proposition 4.2.1: derivative formula for `x ↦ x|x|`. -/
#check (Real.hasDerivAt_mul_abs : ∀ (x : ℝ),
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x)

/- Helper for Proposition 4.2.1: derivative formula for `deriv absCube`. -/
#check (Real.hasDerivAt_deriv_absCube : ∀ (x : ℝ),
    HasDerivAt (deriv Real.absCube) (6 * |x|) x)

/- Helper for Proposition 4.2.1: the second derivative `x ↦ 6|x|` is not differentiable at `0`. 
The historical declaration `helperForProposition_4_2_1_notDifferentiableAt_zero_secondDeriv` is private as
`Real.not_differentiableAt_six_mul_abs_zero` in `ReasLib/Analysis/SpecialFunctions/Pow.lean`.
-/

/- Proposition 4.2.1: for `f(x) = |x|^3`, one has
`f'(x) = 3x|x|` and `f''(x) = 6|x|` for all `x ∈ ℝ`; hence `f` is twice
differentiable on `ℝ`, while `f''` is not differentiable at `0`
(equivalently, `f` is not three times differentiable at `0`). -/
#check (Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero : Differentiable ℝ Real.absCube ∧
      Differentiable ℝ (deriv Real.absCube) ∧
        (∀ x : ℝ, deriv Real.absCube x = 3 * x * |x|) ∧
          (∀ x : ℝ, deriv (deriv Real.absCube) x = 6 * |x|) ∧
            ¬DifferentiableAt ℝ (deriv (deriv Real.absCube)) 0)

/-- Helper for Proposition 4.2.2: open intervals in `ℝ` have no isolated points. -/
lemma helperForProposition_4_2_2_interval_hasNoIsolatedPoints (a r : ℝ) :
    HasNoIsolatedPoints (Set.Ioo (a - r) (a + r)) := by
  intro x hx
  exact mem_closure_iff_clusterPt.2
    (accPt_principal_iff_clusterPt.1 (isOpen_Ioo.preperfect x hx))

/- Helper for Proposition 4.2.2: the `k = 0` termwise coefficient factor is `1`. 
The historical declaration `helperForProposition_4_2_2_kZero_seriesTerm_eq` is private as
`SubtypePowerSeries.seriesTerm_zero` in `ReasLib/Analysis/Analytic/Subtype.lean`.
-/

/- Helper for Proposition 4.2.2: the target series identity for `k = 0`. 
The historical declaration `helperForProposition_4_2_2_seriesFormula_kZero` is private as
`SubtypePowerSeries.seriesFormula_zero` in `ReasLib/Analysis/Analytic/Subtype.lean`.
-/

/-- Helper for Proposition 4.2.2: `IteratedDerivativeSub` agrees pointwise with
`iteratedDerivWithin` on the underlying set. -/
lemma helperForProposition_4_2_2_iteratedDerivativeSub_eq_iteratedDerivWithin
    (E : Set ℝ) (f : E → ℝ) :
    ∀ k x (hx : x ∈ E),
      IteratedDerivativeSub E f k ⟨x, hx⟩ =
        iteratedDerivWithin k (SubtypeExtension E f) E x :=
  iteratedDerivativeSub_eq_iteratedDerivWithin E f

/- Helper for Proposition 4.2.2: smoothness of the ambient extension implies that every
iterated subtype derivative is once differentiable on the set. -/
#check (isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn : ∀ {E : Set ℝ} (f : E → ℝ)
    (hcont : ContDiffOn ℝ ⊤ (SubtypeExtension E f) E)
    (hunique : UniqueDiffOn ℝ E),
    ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n))

/- Helper for Proposition 4.2.2: if all iterated derivatives are once differentiable,
then the recursive notion of `k`-times differentiability holds for every `k`. -/
#check (isKTimesDifferentiableSub_of_allOnceDifferentiable : ∀ {E : Set ℝ} (f : E → ℝ) (hNoIso : HasNoIsolatedPoints E)
    (hOnce : ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n)),
    ∀ k : ℕ, IsKTimesDifferentiableSub E f k)

/-- Helper for Proposition 4.2.2: the interval series data gives
`HasFPowerSeriesWithinOnBall` for the canonical extension. -/
lemma helperForProposition_4_2_2_hasFPowerSeriesWithinOnBall_of_seriesData
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    HasFPowerSeriesWithinOnBall
      (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
      (FormalMultilinearSeries.ofScalars ℝ c)
      (Set.Ioo (a - r) (a + r)) a (ENNReal.ofReal r) :=
  hasFPowerSeriesWithinOnBall_subtype_of_series hr f c hc

/- Helper for Proposition 4.2.2: one-step coefficient recursion for
`iteratedFDerivSeries` evaluated at all-ones. 
The historical declaration `helperForProposition_4_2_2_iteratedFDerivSeriesCoeffOnes_step` is private as
`FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one_succ` in `ReasLib/Analysis/Analytic/IteratedSeries.lean`.
-/

/- Helper for Proposition 4.2.2: closed-form coefficients for
`iteratedFDerivSeries` of `ofScalars`, evaluated at all-ones. -/
#check (FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_coeff_one : ∀ (c : ℕ → ℝ) (k n : ℕ),
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k).coeff n)
      (fun _ : Fin k => (1 : ℝ))
      =
    c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)))

/- Helper for Proposition 4.2.2: explicit term formula for
`iteratedFDerivSeries` of `ofScalars`. -/
#check (FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply : ∀ (c : ℕ → ℝ) (k n : ℕ) (y : ℝ),
    (((FormalMultilinearSeries.ofScalars ℝ c).iteratedFDerivSeries k n)
      (fun _ : Fin n => y))
      (fun _ : Fin k => (1 : ℝ))
      = c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * y ^ n)

/-- Helper for Proposition 4.2.2: series formula for `iteratedDerivWithin` on the interval. -/
lemma helperForProposition_4_2_2_iteratedDerivWithin_series_formula
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ k x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n) ∧
        iteratedDerivWithin k (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
          (Set.Ioo (a - r) (a + r)) x =
          ∑' n : ℕ,
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n :=
  iteratedDerivWithin_subtype_series hr f c hc

/- Helper for Proposition 4.2.2: the interval power-series representation implies that all
iterated subtype derivatives are once differentiable. -/
#check (isOnceDifferentiableSub_iteratedDerivativeSub_of_series : ∀ {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n),
    ∀ n : ℕ,
      IsOnceDifferentiableSub (Set.Ioo (a - r) (a + r))
        (IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f n))

/- Proposition 4.2.2 (Real analytic functions are `k`-times differentiable):
if `f : (a-r, a+r) → ℝ` has a convergent power-series representation
`f(x) = ∑' n, c n * (x-a)^n` on `(a-r, a+r)`, then for every `k : ℕ`,
`f` is `k`-times differentiable on `(a-r, a+r)`, and the `k`-th iterated derivative
has the termwise differentiated series
`∑' n, c (n+k) * ((n+k)! / n!) * (x-a)^n` (equivalently using
`(n+1)(n+2)...(n+k)`, with empty product `1` when `k = 0`). -/
#check (realAnalyticOnInterval_iteratedDerivative_eq_powerSeries : ∀ {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ)
    (hseries :
      ∃ c : ℕ → ℝ,
        ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
          Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
            f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n),
    ∃ c : ℕ → ℝ,
      (∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) ∧
      ∀ k : ℕ,
        IsKTimesDifferentiableSub (Set.Ioo (a - r) (a + r)) f k ∧
          ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
            Summable
              (fun n : ℕ =>
                c (n + k) *
                  ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                    (x - a) ^ n) ∧
              IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨x, hx⟩ =
                ∑' n : ℕ,
                  c (n + k) *
                    ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                      (x - a) ^ n)

end Section02
end Chap04
