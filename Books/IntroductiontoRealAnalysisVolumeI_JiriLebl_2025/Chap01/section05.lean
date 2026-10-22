module

public import ReasLib.Data.Nat.Triangle
public import ReasLib.Analysis.Real.Decimal
public import ReasLib.NumberTheory.IncreasingZeroBlocks
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/- The partial sum `D n` of the decimal expansion determined by `digits`. -/
#check (decimalPrefix : ∀ (digits : ℕ → Fin 10) (n : ℕ),
    ℝ)

/- The decimal digits `digits` approximate `x` with the bounds `D n ≤ x ≤ D n + 1/10^n`. -/
#check (decimalBounds : ∀ (digits : ℕ → Fin 10) (x : ℝ),
    Prop)

/- The decimal digits `digits` approximate `x` with strict lower bounds `D n < x`
and start with a leading `0` digit. -/
#check (decimalBoundsStrict : ∀ (digits : ℕ → Fin 10) (x : ℝ),
    Prop)

/- Expanding one more digit in the decimal prefix. -/
#check (decimalPrefix_succ : ∀ (digits : ℕ → Fin 10) (n : ℕ),
    decimalPrefix digits (n + 1) =
      decimalPrefix digits n + (digits (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1))

#check (decimalPrefix_nonneg : ∀ (digits : ℕ → Fin 10) (n : ℕ),
    0 ≤ decimalPrefix digits n)

#check (decimalPrefix_le_succ : ∀ (digits : ℕ → Fin 10) (n : ℕ),
    decimalPrefix digits n ≤ decimalPrefix digits (n + 1))

#check (decimalPrefix_monotone : ∀ (digits : ℕ → Fin 10),
    Monotone (decimalPrefix digits))

/- Bounding the tail of the decimal prefix by a geometric sum. -/
#check (decimalPrefix_tail_le : ∀ (digits : ℕ → Fin 10) (n k : ℕ),
    decimalPrefix digits (n + k) ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n)

/- Each decimal prefix is bounded above by `1`. -/
#check (decimalPrefix_le_one : ∀ (digits : ℕ → Fin 10) (n : ℕ),
    decimalPrefix digits n ≤ 1)

/- A global bound on any prefix in terms of the `n`-th prefix. -/
#check (decimalPrefix_le_prefix_add : ∀ (digits : ℕ → Fin 10) (n m : ℕ),
    decimalPrefix digits m ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n)

/- Powers `1/10^n` can be made arbitrarily small. -/
#check (exists_pow_lt_of_lt_one : ∀ {x y : ℝ}, 0 < x → y < 1 → ∃ n : ℕ, y ^ n < x)

/- Using the supremum of decimal prefixes gives an `x` satisfying the decimal bounds. -/
#check (exists_sup_decimalBounds : ∀ (digits : ℕ → Fin 10),
    ∃ x ∈ Set.Icc (0 : ℝ) 1, decimalBounds digits x)

/- The value determined by a given digit stream satisfying decimal bounds is unique. -/
#check (decimalBounds_value_unique : ∀ (digits : ℕ → Fin 10) {x y : ℝ}
    (hx : decimalBounds digits x) (hy : decimalBounds digits y),
    x = y)

#check (decimalBounds_strict_of_pos_digits : ∀ {digits : ℕ → Fin 10} {x : ℝ}
    (hzero : digits 0 = 0) (hpos : ∀ n, 0 < (digits (n + 1) : ℝ))
    (h : decimalBounds digits x),
    decimalBoundsStrict digits x)

#check (diagonal_digits_value : ∀ (digits : ℕ → Fin 10)
    (hzero : digits 0 = 0) (hpos : ∀ n, 0 < (digits (n + 1) : ℝ)),
    ∃! y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ decimalBoundsStrict digits y)

#check (exists_digits_decimalBoundsStrict : ∀ {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1),
    ∃ digits : ℕ → Fin 10, decimalBoundsStrict digits x)

#check (decimalBoundsStrict_digits_unique : ∀ {x : ℝ} {digits₁ digits₂ : ℕ → Fin 10}
    (h₁ : decimalBoundsStrict digits₁ x) (h₂ : decimalBoundsStrict digits₂ x),
    digits₁ = digits₂)

/- Proposition 1.5.1.
(i) Every infinite sequence of digits `0.d1d2d3…` represents a unique real number
`x ∈ [0, 1]` such that `D n ≤ x ≤ D n + 1/10^n` for all `n ∈ ℕ`, where `D n` is
the partial sum of the first `n` digits.
(ii) For every `x ∈ (0, 1]` there exists an infinite sequence of digits
representing `x`, and there is a unique representation satisfying
`D n < x ≤ D n + 1/10^n` for all `n ∈ ℕ`. -/
#check (decimal_expansion_properties : (∀ digits : ℕ → Fin 10, ∃! x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ decimalBounds digits x) ∧
      ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 →
        (∃ digits : ℕ → Fin 10, decimalBounds digits x) ∧
          ∃! digits : ℕ → Fin 10, decimalBoundsStrict digits x)

/- Diagonal number built from an enumeration of `(0, 1]` differs from every entry. -/
#check (diagonal_not_in_enumeration : ∀ (f : ℕ → Set.Ioc (0 : ℝ) 1),
    ∃ y ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, y ≠ (f n : ℝ))

/- Theorem 1.5.2 (Cantor): The set `(0, 1]` is uncountable. -/
#check (Cardinal.Real.Ioc_countable_iff (x := (0 : ℝ)) (y := (1 : ℝ)) :
  (Set.Ioc (0 : ℝ) 1).Countable ↔ (1 : ℝ) ≤ 0)

example : ¬ Set.Countable (Set.Ioc (0 : ℝ) 1) := by
  intro h
  have hle := (Cardinal.Real.Ioc_countable_iff (x := (0 : ℝ)) (y := (1 : ℝ))).mp h
  norm_num at hle

/- Proposition 1.5.3: If a rational number `x ∈ (0, 1]` has decimal expansion
`0.d₁d₂d₃…`, then its digits eventually repeat, i.e., there exist positive
integers `N` and `P` such that `dₙ = dₙ₊ₚ` for all `n ≥ N`. -/
#check (rational_decimal_digits_eventually_periodic : ∀ (x : ℚ) (digits : ℕ → Fin 10) (_hx : (x : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
    (hx_digits : decimalBounds digits (x : ℝ)),
    ∃ N P : ℕ, 0 < N ∧ 0 < P ∧ ∀ {n}, N ≤ n → digits n = digits (n + P))

/- Triangular numbers: `triangle n = 1 + 2 + … + n`. -/
#check (Nat.triangle : ℕ → ℕ)

#check (Nat.triangle_zero : Nat.triangle 0 = 0)

#check (Nat.triangle_succ' : ∀ (n : ℕ),
    Nat.triangle (n + 1) = Nat.triangle n + (n + 1))

/- Digits for Example 1.5.4: `1` at triangular indices and `0` otherwise. -/
#check (digitsInc : ℕ → Fin 10)

#check (digitsInc_triangle : ∀ (k : ℕ),
    digitsInc (Nat.triangle (k + 1)) = 1)

#check (digitsInc_zero : ∀ {n : ℕ} (h : ¬ ∃ k, n = Nat.triangle (k + 1)),
    digitsInc n = 0)

#check (digitsInc_le_one : ∀ (n : ℕ),
    (digitsInc n : ℝ) ≤ 1)

#check (triangle_strictMono : StrictMono Nat.triangle)

#check (le_triangle_succ : ∀ (k : ℕ),
    k ≤ Nat.triangle (k + 1))

#check (digitsInc_nonperiodic_gap : ∀ N P, 0 < P → ∃ n ≥ N, digitsInc n = 1 ∧ digitsInc (n + P) = 0)

/- Example 1.5.4: The real number with decimal expansion `0.101001000100001…`,
whose `1`s occur at the positions `1, 3, 6, 10, …` (each separated by an
increasing block of zeros), is irrational. -/
#check (decimalWithIncreasingZeroBlocks : ℝ)

#check (decimalWithIncreasingZeroBlocks_bounds : decimalBoundsStrict digitsInc decimalWithIncreasingZeroBlocks)

/- The number `decimalWithIncreasingZeroBlocks` from Example 1.5.4 is irrational. -/
#check (irrational_decimalWithIncreasingZeroBlocks : Irrational decimalWithIncreasingZeroBlocks)

end
