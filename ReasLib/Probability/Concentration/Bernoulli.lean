/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chernoff bounds for sums of independent Bernoulli variables

The success probabilities may vary across the family. For their sum with
mean `m`, the upper tail at `(1 + δ) m` is bounded by
`(exp δ / (1 + δ)^(1 + δ))^m`, and the lower tail at `(1 - δ) m`
is bounded by `exp (-δ² m / 2)`, for `δ > 0`. The estimates use
independence to factor the moment generating function of the sum.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory unitInterval

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]
variable {n : ℕ} (p : Fin n → I) (X : Fin n → Ω → ℝ)
variable (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (Bin(ℝ, 1, p i)) P)

/-- At nonnegative `δ`, the quadratic `1 - δ + δ² / 2` bounds `exp (-δ)` from above. -/
private lemma exp_neg_le_one_sub_add_sq_half {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hquad : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ :=
    Real.quadratic_le_exp_of_nonneg hδ
  have hpoly_pos : 0 < 1 + δ + δ ^ 2 / 2 := by
    nlinarith [hδ, sq_nonneg δ]
  have hinv : Real.exp (-δ) ≤ (1 + δ + δ ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    simpa [one_div] using (one_div_le_one_div_of_le hpoly_pos hquad)
  have hrecip : (1 + δ + δ ^ 2 / 2)⁻¹ ≤ 1 - δ + δ ^ 2 / 2 := by
    refine (inv_le_iff_one_le_mul₀ hpoly_pos).2 ?_
    have hone : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
      ring_nf
      nlinarith [sq_nonneg (δ ^ 2)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hone
  -- Compare `exp (-δ)` to the reciprocal quadratic lower bound for `exp δ`.
  exact le_trans hinv hrecip

/-- For nonnegative `δ`, the scalar expression `δ * (1 - δ) + exp (-δ) - 1`
is at most `-δ² / 2`. -/
private lemma lower_tail_exponent_le_neg_sq_div_two {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -(δ ^ 2) / 2 := by
  -- Replace `exp (-δ)` by its quadratic upper bound and simplify the scalar exponent.
  have hquad : Real.exp (-δ) - 1 ≤ -δ + δ ^ 2 / 2 := by
    linarith [exp_neg_le_one_sub_add_sq_half (δ := δ) hδ]
  linarith

include hX_law

omit [IsProbabilityMeasure P] in
/-- A Bernoulli partial sum over `s` stays in `[0, s.card]` almost surely. -/
lemma ae_bernoulli_finset_sum_mem_Icc (s : Finset (Fin n)) :
    ∀ᵐ ω ∂P, (∑ i ∈ s, X i ω) ∈ Set.Icc (0 : ℝ) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi hs =>
      -- Extend the interval bound by one Bernoulli coordinate.
      have hs_card_le_succ : (s.card : ℝ) ≤ s.card + 1 := by
        simpa only [Nat.cast_succ] using (Nat.cast_le (α := ℝ)).2 (Nat.le_succ s.card)
      filter_upwards
        [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) (hX_law i), hs] with
        ω hiω hsω
      rcases hsω with ⟨hs_nonneg, hs_le⟩
      rcases hiω with h0 | h1
      · constructor
        · simpa [Finset.sum_insert, hi, h0] using hs_nonneg
        · simpa [Finset.sum_insert, hi, h0] using le_trans hs_le hs_card_le_succ
      · constructor
        · simpa [Finset.sum_insert, hi, h1] using add_nonneg zero_le_one hs_nonneg
        · simpa [Finset.sum_insert, hi, h1, add_comm, add_left_comm, add_assoc] using
            add_le_add_right hs_le 1

omit [IsProbabilityMeasure P] in
/-- The full Bernoulli sum over `Fin n` stays in `[0, n]` almost surely. -/
private lemma ae_bernoulli_sum_mem_Icc :
    ∀ᵐ ω ∂P, (∑ i, X i ω) ∈ Set.Icc (0 : ℝ) n := by
  -- Specialize the finite partial-sum interval bound to the full index set.
  simpa using
    (ae_bernoulli_finset_sum_mem_Icc (P := P) (p := p) (X := X) hX_law Finset.univ)

/-- The moment generating function of coordinate `i` has the affine Bernoulli formula
with success parameter `p i`. -/
private lemma coordinate_mgf_eq (i : Fin n) (t : ℝ) :
    mgf (X i) P t = 1 + (p i : ℝ) * (Real.exp t - 1) := by
  -- This is the one-coordinate mgf formula transported along `hX_law i`.
  exact HasLaw.mgf_of_binomial_one (P := P) t (hX_law i)

include hX_indep

/-- At parameter `-δ`, the moment generating function of a sum of independent
Bernoulli variables is bounded by `exp ((exp (-δ) - 1) * ∑ i, p i)`. -/
lemma mgf_bernoulli_sum_neg_le {δ : ℝ} :
    mgf (∑ i, X i) P (-δ) ≤ Real.exp ((Real.exp (-δ) - 1) * ∑ i, (p i : ℝ)) := by
  have hmgf_prod :
      mgf (∑ i, X i) P (-δ) = ∏ i, mgf (X i) P (-δ) := by
    -- Independence turns the mgf of the sum into the product of the coordinate mgfs.
    exact iIndepFun.mgf_sum₀ (μ := P) (X := X) (t := -δ) hX_indep
      (fun i => (hX_law i).aemeasurable) Finset.univ
  calc
    mgf (∑ i, X i) P (-δ) = ∏ i, (1 + (p i : ℝ) * (Real.exp (-δ) - 1)) := by
      -- Rewrite each factor by the exact Bernoulli mgf formula.
      rw [hmgf_prod]
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [coordinate_mgf_eq (P := P) (p := p) (X := X) hX_law i (-δ)]
    _ ≤ ∏ i, Real.exp ((Real.exp (-δ) - 1) * (p i : ℝ)) := by
      -- Bound each affine Bernoulli factor by the corresponding exponential.
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i hi
        have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
        have hp1 : (p i : ℝ) ≤ 1 := (p i).2.2
        have hleft : 0 ≤ 1 - (p i : ℝ) := sub_nonneg.mpr hp1
        have hright : 0 ≤ (p i : ℝ) * Real.exp (-δ) :=
          mul_nonneg hp0 (le_of_lt (Real.exp_pos _))
        have hnonneg : 0 ≤ (1 - (p i : ℝ)) + (p i : ℝ) * Real.exp (-δ) :=
          add_nonneg hleft hright
        have hrewrite :
            1 + (p i : ℝ) * (Real.exp (-δ) - 1) =
              (1 - (p i : ℝ)) + (p i : ℝ) * Real.exp (-δ) := by
          ring
        rw [hrewrite]
        exact hnonneg
      · intro i hi
        simpa [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc,
          sub_eq_add_neg] using
          (Real.add_one_le_exp ((Real.exp (-δ) - 1) * (p i : ℝ)))
    _ = Real.exp ((Real.exp (-δ) - 1) * ∑ i, (p i : ℝ)) := by
      -- Collapse the product of exponentials into one exponential of a sum.
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum]

/-- For independent Bernoulli variables with success parameters `p i`, the upper tail of
their sum at `(1 + δ) * m` is at most `(exp δ / (1 + δ)^(1 + δ))^m`, where
`m = ∑ i, p i` is the mean and `δ > 0`. -/
theorem measure_bernoulli_sum_ge_le_chernoff
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∑ i, (p i : ℝ)) ≤ ∑ i, X i ω} ≤
      Real.rpow (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) (∑ i, (p i : ℝ)) := by
  let m : ℝ := ∑ i, (p i : ℝ)
  let S : Ω → ℝ := ∑ i, X i
  have hS_eq : S = fun ω ↦ ∑ i, X i ω := by
    funext ω
    simp only [S, Finset.sum_apply]
  have hOneAddDelta : 0 < 1 + δ := by linarith
  have ht : 0 ≤ Real.log (1 + δ) := by
    refine Real.log_nonneg ?_
    linarith
  have hS_meas : AEMeasurable S P := by
    -- Rewrite the local alias `S` back to the canonical finite sum.
    rw [hS_eq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hX_law i).aemeasurable
  have hsum_mem_Icc : ∀ᵐ ω ∂P, (∑ i, X i ω) ∈ Set.Icc (0 : ℝ) n := by
    -- The dedicated full-sum interval lemma keeps the upper-tail side conditions flat.
    exact ae_bernoulli_sum_mem_Icc (P := P) (p := p) (X := X) hX_law
  have hS_le : ∀ᵐ ω ∂P, S ω ≤ n := by
    filter_upwards [hsum_mem_Icc] with ω hω
    simpa [S] using hω.2
  have hS_int :
      Integrable (fun ω ↦ Real.exp (Real.log (1 + δ) * S ω)) P := by
    -- The sum is a.s. bounded by `n`, so the exponential kernel is integrable at the positive
    -- optimizer `log (1 + δ)`.
    exact integrable_exp_mul_of_le (Real.log (1 + δ)) n ht hS_meas hS_le
  have hmgf_le : mgf S P (Real.log (1 + δ)) ≤ Real.exp (δ * m) := by
    have hexp : Real.exp (Real.log (1 + δ)) - 1 = δ := by
      rw [Real.exp_log hOneAddDelta]
      ring
    simpa only [S, m, neg_neg, hexp] using
      (mgf_bernoulli_sum_neg_le P p X hX_indep hX_law (δ := -Real.log (1 + δ)))
  have hbase : 0 < Real.exp δ / Real.rpow (1 + δ) (1 + δ) := by
    exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hOneAddDelta _)
  -- Apply Chernoff at the optimizer `log (1 + δ)` and rewrite the resulting exponential.
  calc
    P.real {ω | (1 + δ) * m ≤ ∑ i, X i ω} = P.real {ω | (1 + δ) * m ≤ S ω} := by
      simp only [S, Finset.sum_apply]
    _ ≤ Real.exp (-Real.log (1 + δ) * ((1 + δ) * m)) * mgf S P (Real.log (1 + δ)) := by
      exact ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) (X := S) ((1 + δ) * m) ht hS_int
    _ ≤ Real.exp (-Real.log (1 + δ) * ((1 + δ) * m)) * Real.exp (δ * m) := by
      gcongr
    _ = Real.exp ((δ - (1 + δ) * Real.log (1 + δ)) * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.rpow (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) m := by
      have hlogbase :
          Real.log (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) =
            δ - (1 + δ) * Real.log (1 + δ) := by
        calc
          Real.log (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) =
              Real.log (Real.exp δ) - Real.log (Real.rpow (1 + δ) (1 + δ)) := by
                exact Real.log_div (Real.exp_ne_zero δ)
                  (ne_of_gt (Real.rpow_pos_of_pos hOneAddDelta _))
          _ = δ - Real.log (Real.rpow (1 + δ) (1 + δ)) := by
            rw [Real.log_exp]
          _ = δ - (1 + δ) * Real.log (1 + δ) := by
            have hlogrpow :
                Real.log (Real.rpow (1 + δ) (1 + δ)) = (1 + δ) * Real.log (1 + δ) :=
              Real.log_rpow hOneAddDelta (1 + δ)
            simpa [sub_eq_add_neg] using congrArg (fun x => δ - x) hlogrpow
      calc
        Real.exp ((δ - (1 + δ) * Real.log (1 + δ)) * m)
            = Real.exp (Real.log (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) * m) := by
                rw [hlogbase]
        _ = Real.rpow (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) m := by
            symm
            exact Real.rpow_def_of_pos hbase m

/-- For independent Bernoulli variables with success parameters `p i`, the lower tail of
their sum at `(1 - δ) * m` is at most `exp (-δ² * m / 2)`, where `m = ∑ i, p i`
is the mean and `δ > 0`. -/
theorem measure_bernoulli_sum_le_le_chernoff
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (∑ i, X i ω) ≤ (1 - δ) * (∑ i, (p i : ℝ))} ≤
      Real.exp (-(δ ^ 2) * (∑ i, (p i : ℝ)) / 2) := by
  let m : ℝ := ∑ i, (p i : ℝ)
  have hnegδ : -δ ≤ 0 := by
    linarith
  let S : Ω → ℝ := ∑ i, X i
  have hS_eq : S = fun ω ↦ ∑ i, X i ω := by
    funext ω
    simp only [S, Finset.sum_apply]
  have hS_meas : AEMeasurable S P := by
    -- Rewrite the local alias `S` back to the canonical finite sum.
    rw [hS_eq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hX_law i).aemeasurable
  have hsum_mem_Icc : ∀ᵐ ω ∂P, (∑ i, X i ω) ∈ Set.Icc (0 : ℝ) n := by
    -- The same interval control feeds the lower-tail integrability argument.
    exact ae_bernoulli_sum_mem_Icc (P := P) (p := p) (X := X) hX_law
  have hS_mem_Icc : ∀ᵐ ω ∂P, S ω ∈ Set.Icc (0 : ℝ) n := by
    -- The sum stays between `0` and `n` almost surely because each coordinate is `{0,1}`-valued.
    filter_upwards [hsum_mem_Icc] with ω hω
    simpa [S] using hω
  have hS_int : Integrable (fun ω ↦ Real.exp (-δ * S ω)) P := by
    -- The a.s. interval bound makes the negative exponential integrable.
    exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc (μ := P) (X := S)
      (a := 0) (b := n) (t := -δ) hS_meas hS_mem_Icc
  have hm_nonneg : 0 ≤ m := by
    -- The mean parameter `m` is a sum of nonnegative Bernoulli parameters.
    exact Finset.sum_nonneg fun i hi => (p i).2.1
  calc
    P.real {ω | (∑ i, X i ω) ≤ (1 - δ) * m} = P.real {ω | S ω ≤ (1 - δ) * m} := by
      simp only [S, Finset.sum_apply]
    _ ≤ Real.exp (-(-δ) * ((1 - δ) * m)) * mgf S P (-δ) := by
      exact ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := P) (X := S) ((1 - δ) * m)
        hnegδ hS_int
    _ ≤ Real.exp (-(-δ) * ((1 - δ) * m)) *
        Real.exp ((Real.exp (-δ) - 1) * m) := by
      exact mul_le_mul_of_nonneg_left
        (mgf_bernoulli_sum_neg_le P p X hX_indep hX_law) (Real.exp_pos _).le
    _ = Real.exp ((δ * (1 - δ) + (Real.exp (-δ) - 1)) * m) := by
      -- Combine the Chernoff prefactor and the mgf estimate into one exponent.
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(δ ^ 2) * m / 2) := by
      apply Real.exp_le_exp.mpr
      have hscalar :
          δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -(δ ^ 2) / 2 :=
        lower_tail_exponent_le_neg_sq_div_two (δ := δ) hδ.le
      have hmul :
          (δ * (1 - δ) + (Real.exp (-δ) - 1)) * m ≤ (-(δ ^ 2) / 2) * m :=
        mul_le_mul_of_nonneg_right hscalar hm_nonneg
      calc
        (δ * (1 - δ) + (Real.exp (-δ) - 1)) * m ≤ (-(δ ^ 2) / 2) * m := hmul
        _ = -(δ ^ 2) * m / 2 := by ring

/-- The Bernstein–Chernoff upper and lower tail bounds hold simultaneously for a sum
of independent Bernoulli variables at any positive relative deviation. -/
theorem bernoulli_sum_chernoff_bounds
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∑ i, (p i : ℝ)) ≤ ∑ i, X i ω} ≤
      Real.rpow (Real.exp δ / Real.rpow (1 + δ) (1 + δ)) (∑ i, (p i : ℝ)) ∧
    P.real {ω | (∑ i, X i ω) ≤ (1 - δ) * (∑ i, (p i : ℝ))} ≤
      Real.exp (-(δ ^ 2) * (∑ i, (p i : ℝ)) / 2) := by
  constructor
  · simpa using
      (measure_bernoulli_sum_ge_le_chernoff
        (P := P) (p := p) (X := X) (hX_indep := hX_indep) (hX_law := hX_law) (δ := δ) hδ)
  · simpa using
      (measure_bernoulli_sum_le_le_chernoff
        (P := P) (p := p) (X := X) (hX_indep := hX_indep) (hX_law := hX_law) (δ := δ) hδ)

end ProbabilityTheory
