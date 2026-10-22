module

public import ReasLib.Analysis.OneVariable.Darboux
public import ReasLib.Analysis.SpecialFunctions.Dirichlet
public import ReasLib.Analysis.SpecialFunctions.Step
public import ReasLib.Analysis.SpecialFunctions.Inv

@[expose] public section

section Chap05
section Section01

open scoped BigOperators

/-- The source presentation of the Dirichlet function as the rational indicator. -/
noncomputable abbrev dirichletFunction : ℝ → ℝ := Real.dirichlet

/- Definition 5.1.1: A partition `P` of `[a, b]` is a finite increasing list
`x₀, x₁, …, xₙ` with `x₀ = a` and `xₙ = b`. Write `Δxᵢ = xᵢ - xᵢ₋₁`. For a
bounded function `f : [a, b] → ℝ`, set `mᵢ = inf {f x | x_{i-1} ≤ x ≤ xᵢ}` and
`Mᵢ = sup {f x | x_{i-1} ≤ x ≤ xᵢ}`, and define the lower Darboux sum
`L(P, f) = ∑ mᵢ Δxᵢ` and the upper Darboux sum `U(P, f) = ∑ Mᵢ Δxᵢ`. -/
#check (IntervalPartition : ℝ → ℝ → Type)
#check (IntervalPartition.delta : ∀ {a b : ℝ} (P : IntervalPartition a b), Fin P.n → ℝ)
#check (lowerTag : ∀ {a b : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b), Fin P.n → ℝ)
#check (upperTag : ∀ {a b : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b), Fin P.n → ℝ)
#check (lowerDarbouxSum : ∀ {a b : ℝ} (f : ℝ → ℝ), IntervalPartition a b → ℝ)
#check (upperDarbouxSum : ∀ {a b : ℝ} (f : ℝ → ℝ), IntervalPartition a b → ℝ)

/- Proposition 5.1.2: If `f : [a, b] → ℝ` is bounded with `m ≤ f x ≤ M` on [a, b]`, then for every partition `P` of `[a, b]` we have `m * (b - a) ≤ L(P, f) ≤ U(P, f) ≤ M * (b - a)`. -/
#check (lower_upper_sum_bounds : {f : ℝ → ℝ} → {a : ℝ} → {b : ℝ} → {m : ℝ} → {M : ℝ} → (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) → (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) → (P : IntervalPartition a b) → m * (b - a) ≤ lowerDarbouxSum f P ∧ lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧ upperDarbouxSum f P ≤ M * (b - a))


/- Definition 5.1.3: The lower Darboux integral `∫̲_a^b f` is the supremum of
all lower Darboux sums over partitions of `[a, b]`; the upper Darboux integral
`∫̅_a^b f` is the infimum of all upper Darboux sums over partitions of
`[a, b]`. We also write these without an explicit integration variable. -/
#check (lowerDarbouxIntegral : ∀ (f : ℝ → ℝ) (a b : ℝ),
    ℝ)

/- See `lowerDarbouxIntegral` for the description of the lower and upper
Darboux integrals. -/
#check (upperDarbouxIntegral : ∀ (f : ℝ → ℝ) (a b : ℝ),
    ℝ)

/- The subset of real numbers consisting of rational points. -/
#check (realRationals : Set ℝ)

/- Example 5.1.4: The Dirichlet function `f : [0, 1] → ℝ` with `f x = 1` on
the rationals and `f x = 0` otherwise satisfies `∫̲₀¹ f = 0` and `∫̅₀¹ f = 1`. -/
#check (Real.dirichlet : ∀ (x : ℝ),
    ℝ)

/- The Dirichlet function only takes values in `[0, 1]`. -/
#check (dirichletFunction_bounds : ∀ (x : ℝ),
    0 ≤ dirichletFunction x ∧ dirichletFunction x ≤ 1)

#check (dirichlet_tags_eq : ∀ (P : IntervalPartition 0 1) (i : Fin P.n),
    lowerTag dirichletFunction P i = 0 ∧
      upperTag dirichletFunction P i = 1)

/-- The total mesh length of a partition of the unit interval is one. -/
lemma intervalPartition_sum_delta (P : IntervalPartition 0 1) :
    (∑ i : Fin P.n, P.delta i) = 1 := by
  simpa using P.sum_delta

#check (dirichlet_darboux_sums : ∀ (P : IntervalPartition 0 1),
    lowerDarbouxSum dirichletFunction P = 0 ∧
      upperDarbouxSum dirichletFunction P = 1)

#check (unitIntervalPartition : IntervalPartition 0 1)

/- See `dirichletFunction`. The lower Darboux integral over `[0, 1]` is zero. -/
#check (dirichletFunction_lower_integral : lowerDarbouxIntegral dirichletFunction 0 1 = 0)

/- See `dirichletFunction`. The upper Darboux integral over `[0, 1]` is one. -/
#check (dirichletFunction_upper_integral : upperDarbouxIntegral dirichletFunction 0 1 = 1)

/- Definition 5.1.6: A partition `P̃` of `[a, b]` is a refinement of a
partition `P` if, viewed as sets of partition points, `P ⊆ P̃`. -/
#check (IntervalPartition.IsRefinement : ∀ {a b : ℝ}, ∀ (P Q : IntervalPartition a b),
    Prop)

/- Proposition 5.1.7: For a bounded function `f : [a, b] → ℝ`, if `P̃` is a
refinement of a partition `P` of `[a, b]`, then `L(P, f) ≤ L(P̃, f)` and
`U(P̃, f) ≤ U(P, f)`. -/
#check (lower_upper_sum_refinement : ∀ {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {P Q : IntervalPartition a b} (hPQ : IntervalPartition.IsRefinement P Q),
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q ∧
      upperDarbouxSum f Q ≤ upperDarbouxSum f P)

/- A partition exists whenever the interval is nonempty. -/
#check (intervalPartition_nonempty : ∀ {a b : ℝ} (hab : a ≤ b),
    Nonempty (IntervalPartition a b))

/- Two partitions admit a common refinement given by the union of their points. -/
#check (intervalPartition_common_refinement : ∀ {a b : ℝ} (P1 P2 : IntervalPartition a b),
    ∃ Q : IntervalPartition a b,
      IntervalPartition.IsRefinement P1 Q ∧ IntervalPartition.IsRefinement P2 Q)

/- A boundedness witness from a two-sided bound on `[a, b]`. -/
#check (bounded_of_between : ∀ {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M),
    ∃ B : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ B)

/- Any lower sum is bounded above by any upper sum. -/
#check (lower_sum_le_upper_sum_any : ∀ {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P1 P2 : IntervalPartition a b),
    lowerDarbouxSum f P1 ≤ upperDarbouxSum f P2)

/- Proposition 5.1.8: If a bounded function `f : [a, b] → ℝ` satisfies
`m ≤ f x ≤ M` on `[a, b]`, then the lower and upper Darboux integrals obey
`m * (b - a) ≤ ∫̲_a^b f ≤ ∫̅_a^b f ≤ M * (b - a)`. -/
#check (lower_upper_integral_bounds : ∀ {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x)
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M),
    m * (b - a) ≤ lowerDarbouxIntegral f a b ∧
      lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b ∧
      upperDarbouxIntegral f a b ≤ M * (b - a))

/- Definition 5.1.9: A bounded function `f : [a, b] → ℝ` is Riemann
integrable if the lower and upper Darboux integrals coincide. The collection of
such functions on `[a, b]` is denoted `ℛ([a, b])`, and when `f` is Riemann
integrable its integral `∫_a^b f` is the common value of the lower and upper
integrals. -/
#check (RiemannIntegrableOn : ∀ (f : ℝ → ℝ) (a b : ℝ),
    Prop)

/- The set `ℛ([a, b])` of Riemann integrable functions on `[a, b]`. -/
#check (riemannIntegrableFunctions : ∀ (a b : ℝ),
    Set (ℝ → ℝ))

/- The Riemann integral of an integrable function is the common value of the
lower and upper Darboux integrals. -/
#check (riemannIntegral : ∀ (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b),
    ℝ)

/- Proposition 5.1.10: If `f : [a, b] → ℝ` is Riemann integrable and
bounded between `m` and `M` on `[a, b]`, then the integral is bounded by
`m * (b - a)` and `M * (b - a)`. -/
#check (riemannIntegral_bounds : ∀ {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : RiemannIntegrableOn f a b)
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M),
    m * (b - a) ≤ riemannIntegral f a b hf ∧
      riemannIntegral f a b hf ≤ M * (b - a))

/- Example 5.1.11: A constant function `f x = c` is Riemann integrable on
`[a, b]`, and its integral is `c * (b - a)`. -/
#check (constant_function_riemannIntegral : ∀ (c a b : ℝ) (hab : a ≤ b),
    ∃ hf : RiemannIntegrableOn (fun _ : ℝ => c) a b,
      riemannIntegral (fun _ : ℝ => c) a b hf = c * (b - a))

/- Example 5.1.12: The step function on `[0, 2]` given by
`f x = 1` for `x < 1`, `f 1 = 1 / 2`, and `f x = 0` for `x > 1` is Riemann
integrable with integral `∫_0^2 f = 1`. -/
#check (stepFunctionExample : ∀ (x : ℝ),
    ℝ)

/- The step function only takes values in `[0, 1]`. -/
#check (stepFunctionExample_bounds : ∀ (x : ℝ),
    0 ≤ stepFunctionExample x ∧ stepFunctionExample x ≤ 1)

/- A partition adapted to the step function with points `0, 1-ε, 1+ε, 2`. -/
#check (stepPartition : ∀ (ε : ℝ) (hε : 0 < ε ∧ ε < 1),
    IntervalPartition 0 2)

#check (stepPartition_sums : ∀ {ε : ℝ} (hε : 0 < ε ∧ ε < 1),
    lowerDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 - ε ∧
      upperDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 + ε)

/- See `stepFunctionExample`. The function is Riemann integrable on `[0, 2]`
and its integral equals `1`. -/
#check (stepFunctionExample_riemannIntegral : ∃ hf : RiemannIntegrableOn stepFunctionExample 0 2,
      riemannIntegral stepFunctionExample 0 2 hf = 1)

/- Proposition 5.1.13: A bounded function `f : [a, b] → ℝ` is Riemann
integrable if for every `ε > 0` there exists a partition `P` of `[a, b]` with
`U(P, f) - L(P, f) < ε`. -/
#check (riemannIntegrable_of_upper_lower_gap : ∀ {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hgap : ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε),
    RiemannIntegrableOn f a b)

/- Example 5.1.14: For every `b > 0` the function `x ↦ 1 / (1 + x)` is
Riemann integrable on `[0, b]`. -/
#check (reciprocal_integrable_on_interval : ∀ {b : ℝ} (hb : 0 < b),
    RiemannIntegrableOn (fun x : ℝ => 1 / (1 + x)) 0 b)

end Section01
end Chap05
