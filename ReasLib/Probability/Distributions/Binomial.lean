/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Nat
import ReasLib.MeasureTheory.Measure.NullSets

/-!
# Moments and absolute continuity of binomial laws

The real-valued binomial law for `n` trials and success probability `p` has
mean `n p`, second factorial moment `n (n - 1) p²`, and variance
`n p (1 - p)`. The module also identifies the endpoint laws as Dirac
measures and characterizes absolute continuity between natural-valued
binomial laws with the same trial count by their supports.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 5 and 7.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-- The real-valued binomial law is almost surely bounded by `n` in
absolute value. -/
lemma ae_abs_le_binomialReal (n : ℕ) (p : I) :
    ∀ᵐ x : ℝ ∂Bin(ℝ, n, p), |x| ≤ n := by
  have hNat : ∀ᵐ k : ℕ ∂Bin(n, p), k ≤ n := by
    -- The nat-valued binomial law is supported on `[0, n]`.
    simpa using
      (ProbabilityTheory.ae_le_of_hasLaw_binomial (n := n) (p := p)
        (X := id) (P := Bin(n, p)) (ProbabilityTheory.HasLaw.id (μ := Bin(n, p))))
  -- Transport the support bound through the defining cast map of `Bin(ℝ, n, p)`.
  rw [show Bin(ℝ, n, p) = Measure.map (Nat.cast : ℕ → ℝ) (Bin(n, p)) by rfl]
  rw [ae_map_iff (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable (measurableSet_setOfPred.2 (by fun_prop))]
  filter_upwards [hNat] with k hk
  simpa [abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k)] using
    (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hk)

/-- The identity random variable belongs to `L²` under `Bin(ℝ, n, p)`. -/
lemma memLp_two_id_binomialReal (n : ℕ) (p : I) :
    MemLp id 2 (Bin(ℝ, n, p)) := by
  -- The almost sure bound by `n` gives every finite `L^p` norm on this probability space.
  exact MemLp.of_bound aestronglyMeasurable_id n (ae_abs_le_binomialReal n p)

/-- The first moment of `Bin(ℝ, n, p)` is `p * n`. -/
lemma integral_id_binomialReal (n : ℕ) (p : I) :
    (∫ x, x ∂Bin(ℝ, n, p)) = p * n := by
  rw [integral_map_cast_binomial (fun x : ℝ ↦ x), ← Nat.range_succ_eq_Iic]
  cases n with
  | zero => simp
  | succ m =>
      let f : ℕ → ℝ := fun k ↦
        ((Nat.choose (m + 1) k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m + 1 - k)) * k
      change ∑ k ∈ Finset.range (m + 2), f k = _
      rw [Finset.sum_range_succ' f (m + 1)]
      have hshift :
          ∑ k ∈ Finset.range (m + 1), f (k + 1) =
            (p * (m + 1)) *
              ∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hchoose : ((Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ)) =
            (m + 1 : ℝ) * (Nat.choose m k : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
        have hpow : (p : ℝ) ^ (k + 1) = (p : ℝ) * (p : ℝ) ^ k := by
          exact pow_succ' _ _
        have hsub : m + 1 - (k + 1) = m - k := by
          omega
        calc
          f (k + 1)
            = (((Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ)) *
                ((p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m + 1 - (k + 1)))) := by
                  simp [f]
                  ring
          _ = (((m + 1 : ℝ) * (Nat.choose m k : ℝ)) *
                (((p : ℝ) * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (m - k))) := by
                  rw [hchoose, hpow, hsub]
          _ = (p * (m + 1)) *
                ((Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
                  ring
      have hsum :
          ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) = 1 := by
        -- This is the binomial theorem at `p + (1 - p) = 1`.
        have hpow := add_pow (p : ℝ) (1 - (p : ℝ)) m
        rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring, one_pow] at hpow
        simpa [mul_comm, mul_left_comm, mul_assoc] using hpow.symm
      have hf0 : f 0 = 0 := by
        simp [f]
      rw [hshift, hsum, hf0]
      simp

/-- After shifting the factorial-second-moment sum by two, each binomial
summand factors through the corresponding `m`-trial binomial term. -/
private lemma binomial_factorialTwo_summand_shift (m k : ℕ) (p : I) (hk : k ≤ m) :
    (((Nat.choose (m + 2) (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) *
        (1 - (p : ℝ)) ^ ((m + 2) - (k + 2))) *
      ((k + 2 : ℝ) * ((k + 2 : ℝ) - 1))) =
      (((m + 2 : ℝ) * (m + 1 : ℝ) * (p : ℝ) ^ 2) *
        ((Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by
  have hchoose1 :
      ((Nat.choose (m + 2) (k + 2) : ℝ) * (k + 2 : ℝ)) =
        (m + 2 : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (k + 1)).symm
  have hchoose2 :
      ((Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ)) =
        (m + 1 : ℝ) * (Nat.choose m k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  have hpow : (p : ℝ) ^ (k + 2) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
    rw [show k + 2 = 2 + k by omega, pow_add]
  have hsub : (m + 2) - (k + 2) = m - k := by
    omega
  -- Normalize the shifted summand before applying the two choose recurrences.
  rw [hsub, hpow]
  calc
    (((Nat.choose (m + 2) (k + 2) : ℝ) * ((p : ℝ) ^ 2 * (p : ℝ) ^ k) *
          (1 - (p : ℝ)) ^ (m - k)) *
        ((k + 2 : ℝ) * ((k + 2 : ℝ) - 1)))
      = ((((Nat.choose (m + 2) (k + 2) : ℝ) * (k + 2 : ℝ)) * (k + 1 : ℝ)) *
          (((p : ℝ) ^ 2 * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (m - k))) := by
            ring
    _ = ((((m + 2 : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) * (k + 1 : ℝ)) *
          (((p : ℝ) ^ 2 * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (m - k))) := by
            rw [hchoose1]
    _ = (((m + 2 : ℝ) * ((m + 1 : ℝ) * (Nat.choose m k : ℝ))) *
          (((p : ℝ) ^ 2 * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (m - k))) := by
            have hchoose2' :
                ((m + 2 : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ)) =
                  (m + 2 : ℝ) * ((m + 1 : ℝ) * (Nat.choose m k : ℝ)) := by
              calc
                ((m + 2 : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ))
                  = (m + 2 : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * (k + 1 : ℝ)) := by
                      ring
                _ = (m + 2 : ℝ) * ((m + 1 : ℝ) * (Nat.choose m k : ℝ)) := by
                      rw [hchoose2]
            exact congrArg
              (fun z : ℝ ↦ z * (((p : ℝ) ^ 2 * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (m - k)))
              hchoose2'
    _ = (((m + 2 : ℝ) * (m + 1 : ℝ) * (p : ℝ) ^ 2) *
          ((Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))) := by
            simpa [mul_assoc, mul_left_comm, mul_comm]

/-- The factorial second moment of `Bin(ℝ, n, p)` is
`n * (n - 1) * p²`. -/
lemma integral_factorialTwo_binomialReal (n : ℕ) (p : I) :
    (∫ x, x * (x - 1) ∂Bin(ℝ, n, p)) = n * (n - 1) * (p : ℝ) ^ 2 := by
  rw [integral_map_cast_binomial (fun x : ℝ ↦ x * (x - 1)), ← Nat.range_succ_eq_Iic]
  cases n with
  | zero => simp
  | succ n =>
      cases n with
      | zero => norm_num [Finset.sum_range_succ]
      | succ m =>
          let f : ℕ → ℝ := fun k ↦
            ((Nat.choose (m + 2) k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m + 2 - k)) *
              ((k : ℝ) * ((k : ℝ) - 1))
          change ∑ k ∈ Finset.range (m + 3), f k = _
          rw [show m + 3 = 2 + (m + 1) by omega, Finset.sum_range_add f 2 (m + 1)]
          have hfirst : ∑ k ∈ Finset.range 2, f k = 0 := by
            -- The first two factorial summands vanish before the index shift starts.
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num [f]
          have hshift :
              ∑ k ∈ Finset.range (m + 1), f (2 + k) =
                (((m + 2 : ℝ) * (m + 1 : ℝ) * (p : ℝ) ^ 2) *
                  ∑ k ∈ Finset.range (m + 1),
                    (Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk' : k ≤ m := by
              exact Nat.le_of_lt_succ (by simpa [Finset.mem_range] using hk)
            -- Rewrite the shifted `k + 2` summand once and factor out the constant term.
            simpa [f, show 2 + k = k + 2 by omega] using
              binomial_factorialTwo_summand_shift m k p hk'
          have hsum :
              ∑ k ∈ Finset.range (m + 1),
                  (Nat.choose m k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) = 1 := by
            -- This is the binomial theorem at `p + (1 - p) = 1`.
            have hpow := add_pow (p : ℝ) (1 - (p : ℝ)) m
            rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring, one_pow] at hpow
            simpa [mul_comm, mul_left_comm, mul_assoc] using hpow.symm
          rw [hfirst, zero_add, hshift, hsum]
          push_cast
          ring

/-- The second moment of `Bin(ℝ, n, p)` is
`(pn)² + p(1-p)n`. -/
lemma integral_sq_binomialReal (n : ℕ) (p : I) :
    (∫ x, x ^ 2 ∂Bin(ℝ, n, p)) = (p * n) ^ 2 + p * (1 - p) * n := by
  have hIntSq := integrable_map_cast_binomial (n := n) (p := p) (fun x : ℝ ↦ x ^ 2)
  have hIntId := integrable_map_cast_binomial (n := n) (p := p) (fun x : ℝ ↦ x)
  have hDecomp :
      (∫ x, x * (x - 1) ∂Bin(ℝ, n, p)) =
        (∫ x, x ^ 2 ∂Bin(ℝ, n, p)) - (∫ x, x ∂Bin(ℝ, n, p)) := by
    -- Rewrite the factorial moment as `E[X²] - E[X]`.
    rw [show (fun x : ℝ ↦ x * (x - 1)) = fun x ↦ x ^ 2 - x by
      funext x
      ring]
    rw [integral_sub hIntSq hIntId]
  -- Solve for `E[X²]` using the factorial-second-moment and mean formulas.
  calc
    (∫ x, x ^ 2 ∂Bin(ℝ, n, p))
      = (∫ x, x * (x - 1) ∂Bin(ℝ, n, p)) + (∫ x, x ∂Bin(ℝ, n, p)) := by
          linarith
    _ = n * (n - 1) * (p : ℝ) ^ 2 + p * n := by
          rw [integral_factorialTwo_binomialReal, integral_id_binomialReal]
    _ = (p * n) ^ 2 + p * (1 - p) * n := by
          ring

/-- The binomial law with parameters `n` and `p` has mean `pn` and
variance `p(1-p)n`. -/
theorem binomialReal_mean_variance (n : ℕ) (p : I) :
    (∫ x, x ∂Bin(ℝ, n, p)) = p * n ∧
      Var[id; Bin(ℝ, n, p)] = p * (1 - p) * n := by
  refine ⟨integral_id_binomialReal n p, ?_⟩
  have hVariance :
      Var[id; Bin(ℝ, n, p)] =
        (∫ x, x ^ 2 ∂Bin(ℝ, n, p)) - (∫ x, x ∂Bin(ℝ, n, p)) ^ 2 := by
    simpa [Pi.pow_apply] using
      (variance_eq_sub (μ := Bin(ℝ, n, p)) (X := id) (memLp_two_id_binomialReal n p))
  -- Substitute the computed moments and close the remaining polynomial identity.
  rw [hVariance, integral_sq_binomialReal n p, integral_id_binomialReal n p]
  ring

open scoped MeasureTheory

variable (n : ℕ) (p q : I)

/-- The endpoint parameter `p = 0` gives the deterministic binomial law at `0`. -/
-- Proof sketch: for parameter `0`, the underlying set-Bernoulli law is `dirac ∅`, and mapping by
-- `Set.ncard` sends `∅` to `0`.
@[simp] theorem binomial_zero_right :
    Bin(n, (0 : I)) = Measure.dirac 0 := by
  rw [ProbabilityTheory.binomial, setBernoulli_zero, Measure.map_dirac' measurable_ncard,
    Set.ncard_empty]

/-- The endpoint parameter `p = 1` gives the deterministic binomial law at `n`. -/
-- Proof sketch: for parameter `1`, the underlying set-Bernoulli law is `dirac (Set.Iio n)`, and
-- `Set.ncard (Set.Iio n) = n`.
@[simp] theorem binomial_one_right :
    Bin(n, (1 : I)) = Measure.dirac n := by
  rw [ProbabilityTheory.binomial, setBernoulli_one, Measure.map_dirac' measurable_ncard,
    Set.ncard_Iio_nat]

/-- The subsets of `Set.Iio n` with cardinality `k` are exactly the
coercions of `((Finset.range n).powersetCard k)`. -/
private lemma cardinalityEvent_eq_image_powersetCardRange (n k : ℕ) :
    {s : Set ℕ | s ⊆ Set.Iio n ∧ s.ncard = k} =
      ((((Finset.range n).powersetCard k).image ((↑) : Finset ℕ → Set ℕ)) : Set (Set ℕ)) := by
  classical
  -- Convert finite subsets of `Set.Iio n` to `Finset`s and back.
  ext s
  constructor
  · intro hs
    rcases hs with ⟨hsub, hcard⟩
    let hsfin : s.Finite := (Set.finite_Iio n).subset hsub
    refine Finset.mem_coe.2 <| Finset.mem_image.2 ?_
    refine ⟨hsfin.toFinset, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_range.mpr (hsub (hsfin.mem_toFinset.mp hx))
      · rw [← Set.ncard_coe_finset, hsfin.coe_toFinset, hcard]
    · exact hsfin.coe_toFinset
  · intro hs
    rcases Finset.mem_coe.1 hs with hs
    rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
    rw [Finset.mem_powersetCard] at ht
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_range.mp (ht.1 (by simpa using hx))
    · simpa only [Set.ncard_coe_finset] using ht.2

/-- Atoms above `n` lie outside the support of `Bin(n, p)`. -/
private lemma binomial_apply_singleton_eq_zero_of_lt {k : ℕ} (hk : n < k) :
    Bin(n, p) ({k} : Set ℕ) = 0 := by
  -- Rewrite the singleton mass by the explicit binomial formula and kill the choose factor.
  have hreal : (Bin(n, p) ({k} : Set ℕ)).toReal = 0 := by
    rw [← measureReal_def, binomial_real_singleton]
    rw [Nat.choose_eq_zero_of_lt hk]
    simp
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top _ _)

/-- For interior parameters, every atom `{k}` with `k ≤ n` has
positive `Bin(n, p)` mass. -/
private lemma binomial_apply_singleton_ne_zero_of_le_of_ne_zero_of_ne_one {k : ℕ} (hk : k ≤ n)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    Bin(n, p) ({k} : Set ℕ) ≠ 0 := by
  -- Inside the support range, each factor in the explicit binomial formula is nonzero.
  have hp0' : (p : ℝ) ≠ 0 := by
    simpa using hp0
  have hp1' : (1 - (p : ℝ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hp1''
    apply hp1
    exact Subtype.ext hp1''.symm
  have hreal : (Bin(n, p) ({k} : Set ℕ)).toReal ≠ 0 := by
    have hchoose : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    have hpow0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0'
    have hpow1 : (1 - (p : ℝ)) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hp1'
    rw [← measureReal_def, binomial_real_singleton]
    exact mul_ne_zero (mul_ne_zero hchoose hpow0) hpow1
  exact (ENNReal.toReal_ne_zero.mp hreal).1

/-- The right endpoint atom `{n}` has positive mass whenever `p ≠ 0`.
-/
private lemma binomial_apply_singleton_self_ne_zero (hp0 : p ≠ 0) :
    Bin(n, p) ({n} : Set ℕ) ≠ 0 := by
  -- At `k = n`, the explicit formula reduces to `p ^ n`.
  have hp0' : (p : ℝ) ≠ 0 := by
    simpa using hp0
  have hreal : (Bin(n, p) ({n} : Set ℕ)).toReal ≠ 0 := by
    rw [← measureReal_def, binomial_real_self]
    exact pow_ne_zero n hp0'
  exact (ENNReal.toReal_ne_zero.mp hreal).1

/-- The left endpoint atom `{0}` has positive mass whenever `p ≠ 1`.
-/
private lemma binomial_apply_singleton_zero_ne_zero (hp1 : p ≠ 1) :
    Bin(n, p) ({0} : Set ℕ) ≠ 0 := by
  -- At `k = 0`, the explicit formula reduces to `(1 - p) ^ n`.
  have hp1' : (1 - (p : ℝ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hp1''
    apply hp1
    exact Subtype.ext hp1''.symm
  have hreal : (Bin(n, p) ({0} : Set ℕ)).toReal ≠ 0 := by
    rw [← measureReal_def, binomial_real_zero]
    exact pow_ne_zero n hp1'
  exact (ENNReal.toReal_ne_zero.mp hreal).1

/-- If `q` is strictly between `0` and `1`, then `Bin(n, p)` is
absolutely continuous with respect to `Bin(n, q)`. -/
private theorem binomial_absolutelyContinuous_of_ne_zero_ne_one (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    Bin(n, p) ≪ Bin(n, q) := by
  -- Reduce absolute continuity to the atomwise support comparison on `ℕ`.
  rw [Measure.absolutelyContinuous_iff_forall_singleton]
  intro k hk
  by_cases hk' : k ≤ n
  · exfalso
    exact
      binomial_apply_singleton_ne_zero_of_le_of_ne_zero_of_ne_one (n := n) (p := q) hk' hq0 hq1 hk
  · -- Outside `{0, ..., n}`, both binomial laws vanish.
    exact binomial_apply_singleton_eq_zero_of_lt (n := n) (p := p) (lt_of_not_ge hk')

/-- The binomial law `Bin(n, p)` is absolutely continuous with respect to
`Bin(n, q)` exactly in the zero-trial case `n = 0`, or else when the degenerate endpoint values of
`q` force the same endpoint values for `p`. -/
-- Proof sketch: identify when the support of `Bin(n, p)` is contained in the support of
-- `Bin(n, q)`. For `n = 0` both laws equal `dirac 0`, while for `n > 0` the only
-- obstructions come from the degenerate endpoint cases `q = 0` and `q = 1`.
theorem binomial_absolutelyContinuous_iff :
    Bin(n, p) ≪ Bin(n, q) ↔
      n = 0 ∨ (q = 0 → p = 0) ∧ (q = 1 → p = 1) := by
  constructor
  · intro h
    by_cases hn : n = 0
    · -- For zero trials, both binomial laws are the same deterministic measure.
      exact Or.inl hn
    · refine Or.inr ?_
      constructor
      · intro hq0
        by_cases hp0 : p = 0
        · exact hp0
        · -- If `q = 0`, the atom `{n}` is null under `Bin(n, q)` but not under `Bin(n, p)`.
          have hq_atom : Bin(n, q) ({n} : Set ℕ) = 0 := by
            rw [hq0, binomial_zero_right]
            simp [hn]
          have hp_atom : Bin(n, p) ({n} : Set ℕ) ≠ 0 :=
            binomial_apply_singleton_self_ne_zero (n := n) (p := p) hp0
          exact (hp_atom (h hq_atom)).elim
      · intro hq1
        by_cases hp1 : p = 1
        · exact hp1
        · -- If `q = 1`, the atom `{0}` is null under `Bin(n, q)` but not under `Bin(n, p)`.
          have hq_atom : Bin(n, q) ({0} : Set ℕ) = 0 := by
            rw [hq1, binomial_one_right]
            simp [hn]
          have hp_atom : Bin(n, p) ({0} : Set ℕ) ≠ 0 :=
            binomial_apply_singleton_zero_ne_zero (n := n) (p := p) hp1
          exact (hp_atom (h hq_atom)).elim
  · intro h
    rcases h with hn | hq
    · -- Zero trials reduce both laws to the same Dirac mass.
      simpa only [hn, ProbabilityTheory.binomial_zero] using
        (show Measure.dirac (0 : ℕ) ≪ Measure.dirac 0 from Measure.AbsolutelyContinuous.rfl)
    · by_cases hq0 : q = 0
      · -- When `q = 0`, the hypothesis forces `p = 0`, so both measures coincide.
        have hp0 : p = 0 := hq.1 hq0
        simpa [hq0, hp0] using
          (show Measure.dirac 0 ≪ Measure.dirac 0 from Measure.AbsolutelyContinuous.rfl)
      · by_cases hq1 : q = 1
        · -- When `q = 1`, the hypothesis forces `p = 1`, so both measures coincide.
          have hp1 : p = 1 := hq.2 hq1
          simpa [hq1, hp1] using
            (show Measure.dirac n ≪ Measure.dirac n from Measure.AbsolutelyContinuous.rfl)
        · -- The remaining case is the interior-parameter support comparison.
          exact binomial_absolutelyContinuous_of_ne_zero_ne_one (n := n) (p := p) (q := q) hq0 hq1

end ProbabilityTheory
