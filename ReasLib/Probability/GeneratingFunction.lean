/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Probability generating functions on the natural numbers

The probability generating function of a law on the natural numbers is
the power series with the singleton masses as coefficients. It maps
`[0, 1]` into itself monotonically, takes the value of the mass at zero
when evaluated at zero, and equals one at one. If the law is supported on
`{0, 1}`, the series is affine. The module also defines the extended
nonnegative mean of a Galton–Watson offspring law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

public section

open scoped BigOperators

/-- The real-valued power-series extension of the probability generating function of a law on
`ℕ`. -/
noncomputable abbrev probabilityGeneratingFunctionReal (p : PMF ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (p n).toReal * z ^ n

/-- The real-valued pgf evaluates to its defining power series. -/
theorem probabilityGeneratingFunctionReal_apply (p : PMF ℕ) (z : ℝ) :
    probabilityGeneratingFunctionReal p z = ∑' n : ℕ, (p n).toReal * z ^ n := by
  rfl

/-- The real-valued pgf takes nonnegative values on the unit interval. -/
theorem probabilityGeneratingFunctionReal_nonneg (p : PMF ℕ) (z : Set.Icc (0 : ℝ) 1) :
    0 ≤ probabilityGeneratingFunctionReal p z := by
  refine tsum_nonneg ?_
  intro n
  exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg z.2.1 n)

/-- The real-valued pgf is bounded above by `1` on the unit interval. -/
theorem probabilityGeneratingFunctionReal_le_one (p : PMF ℕ) (z : Set.Icc (0 : ℝ) 1) :
    probabilityGeneratingFunctionReal p z ≤ 1 := by
  have hp_summable : Summable (fun n : ℕ ↦ (p n).toReal) := by
    simpa using ENNReal.summable_toReal p.tsum_coe_ne_top
  have hpgf_summable : Summable (fun n : ℕ ↦ (p n).toReal * (z : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ ↦ (p n).toReal) ?_ ?_ hp_summable
    · intro n
      exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg z.2.1 n)
    · intro n
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ z.2.1 z.2.2)
  have hp_tsum : ∑' n : ℕ, (p n).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← p.tsum_coe, ENNReal.tsum_toReal_eq]
    intro n
    exact p.apply_ne_top n
  calc
    probabilityGeneratingFunctionReal p z = ∑' n : ℕ, (p n).toReal * (z : ℝ) ^ n := rfl
    _ ≤ ∑' n : ℕ, (p n).toReal :=
      hpgf_summable.tsum_le_tsum
        (fun n ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ z.2.1 z.2.2))
        hp_summable
    _ = 1 := hp_tsum

/-- The real-valued pgf maps the unit interval into itself. -/
theorem probabilityGeneratingFunctionReal_mem_unitInterval (p : PMF ℕ) (z : Set.Icc (0 : ℝ) 1) :
    probabilityGeneratingFunctionReal p z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨probabilityGeneratingFunctionReal_nonneg p z, probabilityGeneratingFunctionReal_le_one p z⟩

/-- For an `ℕ`-valued law `p`, its probability generating function is the map
`z ↦ ∑' n, P[X = n] z^n` from `[0,1]` to `[0,1]`, with the convention `0^0 = 1`. -/
@[expose]
noncomputable def probabilityGeneratingFunction (p : PMF ℕ) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun z ↦
    ⟨probabilityGeneratingFunctionReal p z, probabilityGeneratingFunctionReal_mem_unitInterval p z⟩

/-- On `[0,1]`, the subtype-valued pgf is the real-valued pgf with its range restricted back to
`[0,1]`. -/
theorem probabilityGeneratingFunction_coe_eq_real (p : PMF ℕ) (z : Set.Icc (0 : ℝ) 1) :
    (probabilityGeneratingFunction p z : ℝ) = probabilityGeneratingFunctionReal p z := by
  rfl

/-- The probability generating function evaluates to the defining power series of the law. -/
theorem probabilityGeneratingFunction_apply (p : PMF ℕ) (z : Set.Icc (0 : ℝ) 1) :
    (probabilityGeneratingFunction p z : ℝ) =
      ∑' n : ℕ, (p n).toReal * (z : ℝ) ^ n := by
  rw [probabilityGeneratingFunction_coe_eq_real, probabilityGeneratingFunctionReal_apply]

/-- The probability generating function at zero gives the mass at zero. -/
theorem probabilityGeneratingFunction_apply_zero (p : PMF ℕ) :
    (probabilityGeneratingFunction p ⟨0, by simp⟩ : ℝ) = (p 0).toReal := by
  -- Proof comment: in the pgf series, only the zeroth term survives because `0 ^ (k + 1) = 0`.
  rw [probabilityGeneratingFunction_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- The expected offspring number of the Galton--Watson law `p`, written as the extended real
series `∑ k p_k`. -/
noncomputable abbrev galtonWatsonOffspringMean (p : PMF ℕ) : ENNReal :=
  ∑' k : ℕ, (k : ENNReal) * p k

/-- The offspring mean is the `ENNReal` series `∑' k, k * p k`. -/
theorem galtonWatsonOffspringMean_eq_tsum (p : PMF ℕ) :
    galtonWatsonOffspringMean p = ∑' k : ℕ, (k : ENNReal) * p k := by
  -- This is just the defining abbreviation.
  rfl

/-- The real offspring probability generating function takes the value `1` at `1`. -/
theorem ProbabilityTheory.PGF.apply_one (p : PMF ℕ) :
    probabilityGeneratingFunctionReal p 1 = 1 := by
  rw [probabilityGeneratingFunctionReal_apply]
  have hp_tsum : ∑' n : ℕ, (p n).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← p.tsum_coe, ENNReal.tsum_toReal_eq]
    intro n
    exact p.apply_ne_top n
  simpa using hp_tsum

/-- The real offspring probability generating function is monotone on the
unit interval. -/
theorem ProbabilityTheory.PGF.monotoneOn (p : PMF ℕ) :
    MonotoneOn (probabilityGeneratingFunctionReal p) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hCoeffSummable : Summable (fun n : ℕ ↦ (p n).toReal) := by
    simpa using ENNReal.summable_toReal p.tsum_coe_ne_top
  have hxSummable : Summable (fun n : ℕ ↦ (p n).toReal * x ^ n) := by
    -- The pgf series is dominated termwise by the coefficient series on `[0,1]`.
    refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦ (p n).toReal) (fun n ↦ ?_)
      (fun n ↦ ?_) hCoeffSummable
    · exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 _)
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2)
  have hySummable : Summable (fun n : ℕ ↦ (p n).toReal * y ^ n) := by
    -- The same domination argument works at the larger point `y`.
    refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦ (p n).toReal) (fun n ↦ ?_)
      (fun n ↦ ?_) hCoeffSummable
    · exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hy.1 _)
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hy.1 hy.2)
  -- Compare the pgf values termwise.
  rw [probabilityGeneratingFunctionReal_apply, probabilityGeneratingFunctionReal_apply]
  exact hxSummable.tsum_le_tsum
    (fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy n) ENNReal.toReal_nonneg)
    hySummable

/-- If all offspring mass above `1` vanishes, then the real pgf is the
affine map `z ↦ p 0 + p 1 * z`. -/
theorem ProbabilityTheory.PGF.eq_affine_of_no_mass_ge_two
    (p : PMF ℕ) (hlin : ∀ k : ℕ, 2 ≤ k → p k = 0) (z : ℝ) :
    probabilityGeneratingFunctionReal p z = (p 0).toReal + (p 1).toReal * z := by
  let f : ℕ → ℝ := fun n ↦ (p n).toReal * z ^ n
  have htail : Summable (fun n : ℕ ↦ f (n + 2)) := by
    -- Past degree `1`, every coefficient vanishes identically.
    simp [f, hlin, Nat.le_add_left 2]
  have hsum : Summable f := (summable_nat_add_iff 2).1 htail
  have hsplit := Summable.sum_add_tsum_nat_add 2 hsum
  have htailZero : ∑' n : ℕ, f (n + 2) = 0 := by
    -- The tail sum collapses because each tail term is already zero.
    simp [f, hlin, Nat.le_add_left 2]
  -- Split the series after the first two terms and discard the zero tail.
  rw [probabilityGeneratingFunctionReal_apply]
  calc
    ∑' n : ℕ, f n = ∑ n ∈ Finset.range 2, f n + ∑' n : ℕ, f (n + 2) := by
      symm
      exact hsplit
    _ = ∑ n ∈ Finset.range 2, f n := by rw [htailZero, add_zero]
    _ = (p 0).toReal + (p 1).toReal * z := by
      simp [f, Finset.sum_range_succ]
