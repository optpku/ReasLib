/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Entropy
public import ReasLib.Analysis.Convex.Softmax
public import ReasLib.Analysis.Convex.LogSumExp
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Entropy regularization on the simplex

Adding positive multiples of Shannon entropy to a linear score on the
standard simplex gives a unique maximizer, the softmax of the scores divided
by the smoothing parameter. The optimum is the scaled log-sum-exp, and the
gap at any simplex point is the smoothing parameter times its
Kullback–Leibler divergence from the softmax distribution.

These formulas also apply to scores obtained by evaluating affine models
at a common point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
* Yurii Nesterov, “Smooth minimization of non-smooth functions”, Section 4.
-/

public section

noncomputable section

open scoped BigOperators

section

variable (m : ℕ+)

/-- The entropy-regularized linear functional on the standard simplex `Δ_m` for a positive
smoothing parameter `μ`. The entropy term is carried by
`normalizedEntropyProxFunction`; the convention `0 \log 0 = 0` is realized by `Real.log 0 = 0`. -/
@[expose] def entropyRegularizedSimplexObjective
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) : ↥(standardSimplex ℝ (Fin (m : ℕ))) → ℝ :=
  fun u ↦
    ∑ j : Fin (m : ℕ), u j * s j -
      (μ : ℝ) * normalizedEntropyProxFunction m u + (μ : ℝ) * Real.log (m : ℝ)

-- Proof sketch: unfold `entropyRegularizedSimplexObjective`.
/-- Evaluating `entropyRegularizedSimplexObjective m μ s` gives the coordinate formula
`∑_j u_j s_j - μ ∑_j u_j log u_j`. -/
theorem entropyRegularizedSimplexObjective_apply
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    entropyRegularizedSimplexObjective m μ s u =
      ∑ j : Fin (m : ℕ), u j * s j - (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j) := by
  rw [entropyRegularizedSimplexObjective, normalizedEntropyProxFunction_apply]
  ring

/-- The exponential denominator appearing in the positive-temperature softmax formula. -/
@[expose] def entropySimplexSoftmaxDenominator (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) : ℝ :=
  ∑ i : Fin (m : ℕ), Real.exp (s i / (μ : ℝ))

-- Proof sketch: every summand `Real.exp (s i / μ)` is strictly positive, and the finite index type
-- `Fin (m : ℕ)` is nonempty because `m : ℕ+`.
/-- The softmax denominator is strictly positive. -/
theorem entropySimplexSoftmaxDenominator_pos (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) :
    0 < entropySimplexSoftmaxDenominator m μ s := by
  exact eta_sum_exp_pos μ s

-- Proof sketch: each coordinate of the displayed function is nonnegative because `Real.exp` is
-- positive, and the normalization by the denominator makes the coordinate sum equal to `1`.
/-- The normalized exponential weights define a point of the standard simplex. -/
theorem entropySimplexSoftmax_mem_stdSimplex (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) :
    (fun j : Fin (m : ℕ) ↦
      Real.exp (s j / (μ : ℝ)) / entropySimplexSoftmaxDenominator m μ s) ∈
        standardSimplex ℝ (Fin (m : ℕ)) := by
  exact softmax_point_mem_stdSimplex (fun j : Fin (m : ℕ) ↦ s j / (μ : ℝ))

/-- The canonical softmax point in `Δ_m` associated to `s` and the positive smoothing parameter
`μ`. -/
@[expose] def entropySimplexSoftmax
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) : ↥(standardSimplex ℝ (Fin (m : ℕ))) :=
  ⟨fun j : Fin (m : ℕ) ↦
      Real.exp (s j / (μ : ℝ)) / entropySimplexSoftmaxDenominator m μ s,
    entropySimplexSoftmax_mem_stdSimplex m μ s⟩

-- Proof sketch: unfold `entropySimplexSoftmax`.
/-- The coordinates of `entropySimplexSoftmax m μ s` are the normalized exponentials
`exp (s_j / μ) / \sum_i exp (s_i / μ)`. -/
theorem entropySimplexSoftmax_apply (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (j : Fin (m : ℕ)) :
    entropySimplexSoftmax m μ s j =
      Real.exp (s j / (μ : ℝ)) / entropySimplexSoftmaxDenominator m μ s := rfl

/-- Every coordinate of the simplex softmax point is strictly positive. -/
theorem entropySimplexSoftmax_pos
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (j : Fin (m : ℕ)) :
    0 < entropySimplexSoftmax m μ s j := by
  -- The numerator is a positive exponential, and the denominator is positive as well.
  rw [entropySimplexSoftmax_apply]
  exact div_pos (Real.exp_pos _) (entropySimplexSoftmaxDenominator_pos (m := m) μ s)

/-- The gap from the log-sum-exp value to the entropy-regularized simplex objective is the
softmax-weighted Kullback–Leibler sum scaled by the positive temperature. -/
theorem eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    η μ s - entropyRegularizedSimplexObjective m μ s u =
      (μ : ℝ) * ∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
        InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j) := by
  let p : ↥(standardSimplex ℝ (Fin (m : ℕ))) := entropySimplexSoftmax m μ s
  let Z : ℝ := entropySimplexSoftmaxDenominator m μ s
  have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.property
  have hsum_p : ∑ j : Fin (m : ℕ), p j = 1 := standardSimplex.sum_eq_one p
  have hsum_u : ∑ j : Fin (m : ℕ), u j = 1 := standardSimplex.sum_eq_one u
  have hp : ∀ j : Fin (m : ℕ), 0 < p j := by
    -- This is the positivity bridge needed for divisions and logarithms.
    intro j
    simpa [p] using entropySimplexSoftmax_pos (m := m) μ s j
  have hweighted_kl :
      (μ : ℝ) * ∑ j : Fin (m : ℕ), p j * InformationTheory.klFun (u j / p j) =
        (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) := by
    have hsplit :
        ∑ j : Fin (m : ℕ), (u j * Real.log (u j / p j) + p j - u j) =
          ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) +
            ∑ j : Fin (m : ℕ), p j - ∑ j : Fin (m : ℕ), u j := by
      -- Split the weighted KL sum into the logarithmic part and the affine correction.
      calc
        ∑ j : Fin (m : ℕ), (u j * Real.log (u j / p j) + p j - u j)
            = ∑ j : Fin (m : ℕ), (u j * Real.log (u j / p j) + (p j - u j)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
        _ = (∑ j : Fin (m : ℕ), u j * Real.log (u j / p j)) +
              ∑ j : Fin (m : ℕ), (p j - u j) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) +
              ∑ j : Fin (m : ℕ), p j - ∑ j : Fin (m : ℕ), u j := by
              rw [Finset.sum_sub_distrib]
              ring
    -- Expand `klFun` and cancel the simplex affine terms using the sum-to-one constraints.
    calc
      (μ : ℝ) * ∑ j : Fin (m : ℕ), p j * InformationTheory.klFun (u j / p j)
          = (μ : ℝ) * ∑ j : Fin (m : ℕ), (u j * Real.log (u j / p j) + p j - u j) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [InformationTheory.klFun_apply]
              have hp_ne : p j ≠ 0 := (hp j).ne'
              field_simp [hp_ne]
      _ = (μ : ℝ) * (∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) +
            ∑ j : Fin (m : ℕ), p j - ∑ j : Fin (m : ℕ), u j) := by
            rw [hsplit]
      _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) := by
            rw [hsum_p, hsum_u]
            ring
  have hlog_ratio :
      ∀ j : Fin (m : ℕ),
        u j * Real.log (u j / p j) = u j * Real.log (u j) - u j * Real.log (p j) := by
    -- Move the logarithm of the quotient into a difference of logarithms.
    intro j
    by_cases huj : u j = 0
    · simp [huj]
    · rw [Real.log_div huj (hp j).ne']
      ring
  have hratio_sum :
      ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) =
        ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
          ∑ j : Fin (m : ℕ), u j * Real.log (p j) := by
    -- Summing the pointwise quotient identity isolates the entropy term and the softmax term.
    calc
      ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j)
          = ∑ j : Fin (m : ℕ), (u j * Real.log (u j) - u j * Real.log (p j)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              exact hlog_ratio j
      _ = ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
            ∑ j : Fin (m : ℕ), u j * Real.log (p j) := by
            rw [Finset.sum_sub_distrib]
  have hlog_p :
      ∀ j : Fin (m : ℕ), Real.log (p j) = s j / (μ : ℝ) - Real.log Z := by
    -- The softmax logarithm is the score divided by `μ` minus the log denominator.
    intro j
    dsimp [p, Z]
    rw [entropySimplexSoftmax_apply]
    rw [Real.log_div (Real.exp_pos _).ne'
      (entropySimplexSoftmaxDenominator_pos (m := m) μ s).ne']
    rw [Real.log_exp]
  have hscaled_sum :
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * (s j / (μ : ℝ)) =
        ∑ j : Fin (m : ℕ), u j * s j := by
    -- Multiplying by `μ` clears the softmax scaling factor.
    calc
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * (s j / (μ : ℝ))
          = ∑ j : Fin (m : ℕ), (μ : ℝ) * (u j * (s j / (μ : ℝ))) := by
              rw [Finset.mul_sum]
      _ = ∑ j : Fin (m : ℕ), u j * s j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            field_simp [hμ_ne]
  have hconst_sum :
      ∑ j : Fin (m : ℕ), u j * Real.log Z =
        Real.log Z * ∑ j : Fin (m : ℕ), u j := by
    -- The denominator log is a constant across the finite sum.
    calc
      ∑ j : Fin (m : ℕ), u j * Real.log Z
          = ∑ j : Fin (m : ℕ), Real.log Z * u j := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = Real.log Z * ∑ j : Fin (m : ℕ), u j := by
            rw [Finset.mul_sum]
  have hsum_log_p :
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (p j) =
        ∑ j : Fin (m : ℕ), u j * s j - (μ : ℝ) * Real.log Z := by
    -- Substitute the explicit logarithm of the softmax coordinates and simplify.
    calc
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (p j)
          = (μ : ℝ) * ∑ j : Fin (m : ℕ), (u j * (s j / (μ : ℝ)) - u j * Real.log Z) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hlog_p j]
              ring
      _ = (μ : ℝ) * (∑ j : Fin (m : ℕ), u j * (s j / (μ : ℝ)) -
            ∑ j : Fin (m : ℕ), u j * Real.log Z) := by
            rw [Finset.sum_sub_distrib]
      _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * (s j / (μ : ℝ)) -
            (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log Z := by
            ring
      _ = ∑ j : Fin (m : ℕ), u j * s j -
            (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log Z := by
            rw [hscaled_sum]
      _ = ∑ j : Fin (m : ℕ), u j * s j -
            (μ : ℝ) * (Real.log Z * ∑ j : Fin (m : ℕ), u j) := by
            rw [hconst_sum]
      _ = ∑ j : Fin (m : ℕ), u j * s j - (μ : ℝ) * Real.log Z := by
            rw [hsum_u]
            ring
  have hratio_gap :
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) =
        η μ s - entropyRegularizedSimplexObjective m μ s u := by
    -- Replace the softmax logarithm by the score data and compare with the objective formula.
    calc
      (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j)
          = (μ : ℝ) * (∑ j : Fin (m : ℕ), u j * Real.log (u j) -
              ∑ j : Fin (m : ℕ), u j * Real.log (p j)) := by
              rw [hratio_sum]
      _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
            (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (p j) := by
            ring
      _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
            (∑ j : Fin (m : ℕ), u j * s j - (μ : ℝ) * Real.log Z) := by
            rw [hsum_log_p]
      _ = η μ s - entropyRegularizedSimplexObjective m μ s u := by
            rw [eta_apply, entropyRegularizedSimplexObjective_apply]
            simp [Z, entropySimplexSoftmaxDenominator, div_eq_mul_inv]
            ring
  -- Combine the quotient rewrite with the weighted-KL expansion to obtain the objective gap.
  calc
    η μ s - entropyRegularizedSimplexObjective m μ s u
        = (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j / p j) := by
            rw [← hratio_gap]
    _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), p j * InformationTheory.klFun (u j / p j) := by
          rw [hweighted_kl]
    _ = (μ : ℝ) * ∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
          InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j) := by
          rfl

/-- The softmax-weighted Kullback–Leibler sum vanishes exactly at the
softmax point. -/
theorem softmax_weighted_kl_eq_zero_iff
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    (∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
        InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j) = 0) ↔
      u = entropySimplexSoftmax m μ s := by
  let p : ↥(standardSimplex ℝ (Fin (m : ℕ))) := entropySimplexSoftmax m μ s
  have hp : ∀ j : Fin (m : ℕ), 0 < p j := by
    -- The simplex softmax is strictly positive coordinatewise.
    intro j
    simpa [p] using entropySimplexSoftmax_pos (m := m) μ s j
  constructor
  · intro hsum
    apply Subtype.ext
    funext j
    have hnonneg :
        ∀ i ∈ Finset.univ, 0 ≤ p i * InformationTheory.klFun (u i / p i) := by
      -- Every KL term is nonnegative, and the weights are positive.
      intro i hi
      refine mul_nonneg (le_of_lt (hp i)) ?_
      refine InformationTheory.klFun_nonneg ?_
      exact div_nonneg (standardSimplex.zero_le u i) (le_of_lt (hp i))
    have hterm : p j * InformationTheory.klFun (u j / p j) = 0 := by
      -- A sum of nonnegative terms can be zero only if each summand is zero.
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum j (Finset.mem_univ j)
    have hkl : InformationTheory.klFun (u j / p j) = 0 := by
      exact (mul_eq_zero.mp hterm).resolve_left (hp j).ne'
    have hratio : u j / p j = 1 := by
      refine (InformationTheory.klFun_eq_zero_iff ?_).1 hkl
      exact div_nonneg (standardSimplex.zero_le u j) (le_of_lt (hp j))
    have hp_ne : p j ≠ 0 := (hp j).ne'
    -- Multiply the ratio identity back by `p j` to recover equality of coordinates.
    have hcoord := congrArg (fun t : ℝ ↦ t * p j) hratio
    change u j = p j
    simpa [hp_ne] using hcoord
  · intro hu
    subst hu
    -- At the softmax point every KL term is `klFun 1 = 0`.
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hpj_ne : p j ≠ 0 := (hp j).ne'
    simp [p, hpj_ne, InformationTheory.klFun_one]

-- Proof sketch: use strict concavity of `u ↦ ∑_j u_j s_j - μ ∑_j u_j log u_j` on the simplex,
-- derive the first-order optimality equations with the simplex constraint, and solve them to get
-- the normalized exponential formula.
/-- A simplex point maximizes the entropy-regularized linear functional exactly when it
is the canonical softmax point `u_μ(s)`. -/
lemma entropyRegularizedSimplexObjective_isMaxOn_iff
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    IsMaxOn (entropyRegularizedSimplexObjective m μ s) Set.univ u ↔
      u = entropySimplexSoftmax m μ s := by
  let p : ↥(standardSimplex ℝ (Fin (m : ℕ))) := entropySimplexSoftmax m μ s
  have hupper :
      ∀ v : ↥(standardSimplex ℝ (Fin (m : ℕ))), entropyRegularizedSimplexObjective m μ s v ≤ η μ s := by
    intro v
    -- The KL decomposition gives a nonnegative gap between `η μ s` and the objective.
    have hgap_nonneg :
        0 ≤ η μ s - entropyRegularizedSimplexObjective m μ s v := by
      rw [eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl (m := m)
        (μ := μ) (s := s) (u := v)]
      refine mul_nonneg μ.property.le ?_
      refine Finset.sum_nonneg ?_
      intro j hj
      refine mul_nonneg (le_of_lt (entropySimplexSoftmax_pos (m := m) μ s j)) ?_
      refine InformationTheory.klFun_nonneg ?_
      exact div_nonneg (standardSimplex.zero_le v j) <|
        le_of_lt (entropySimplexSoftmax_pos (m := m) μ s j)
    linarith
  have hsoftmax_value :
      entropyRegularizedSimplexObjective m μ s p = η μ s := by
    -- Specializing the KL identity at the softmax point makes every term equal `klFun 1 = 0`.
    have hgap :
        η μ s - entropyRegularizedSimplexObjective m μ s p = 0 := by
      rw [eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl (m := m)
        (μ := μ) (s := s) (u := p)]
      have hsum_zero :
          ∑ j : Fin (m : ℕ), p j * InformationTheory.klFun (p j / p j) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        have hpj_ne : p j ≠ 0 := (entropySimplexSoftmax_pos (m := m) μ s j).ne'
        simp [p, hpj_ne, InformationTheory.klFun_one]
      have hsum_zero' :
          ∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
            InformationTheory.klFun (p j / entropySimplexSoftmax m μ s j) = 0 := by
        simpa [p] using hsum_zero
      rw [hsum_zero']
      ring
    exact (sub_eq_zero.mp hgap).symm
  constructor
  · intro huMax
    rw [isMaxOn_iff] at huMax
    -- Compare the current maximizer with the softmax value and force equality in the KL gap.
    have hp_le : entropyRegularizedSimplexObjective m μ s p ≤
        entropyRegularizedSimplexObjective m μ s u :=
      huMax p (by simp)
    have hη_le :
        η μ s ≤ entropyRegularizedSimplexObjective m μ s u := by
      simpa [hsoftmax_value] using hp_le
    have hgap_zero :
        η μ s - entropyRegularizedSimplexObjective m μ s u = 0 := by
      linarith [hupper u, hη_le]
    rw [eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl (m := m)
      (μ := μ) (s := s) (u := u)] at hgap_zero
    have hsum_zero :
        ∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
          InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j) = 0 := by
      exact (mul_eq_zero.mp hgap_zero).resolve_left (show (μ : ℝ) ≠ 0 from ne_of_gt μ.property)
    simpa [p] using
      (softmax_weighted_kl_eq_zero_iff (m := m) (μ := μ) (s := s) (u := u)).1 hsum_zero
  · intro hu
    subst hu
    rw [isMaxOn_iff]
    intro v hv
    -- Every feasible point is bounded above by `η μ s`, and the softmax attains that value.
    calc
      entropyRegularizedSimplexObjective m μ s v ≤ η μ s := hupper v
      _ = entropyRegularizedSimplexObjective m μ s p := hsoftmax_value.symm
      _ = entropyRegularizedSimplexObjective m μ s (entropySimplexSoftmax m μ s) := by
            simp [p]

-- Proof sketch: substitute the explicit softmax coordinates into the entropy term, rewrite
-- `log u_j = s_j / μ - log (∑_i exp (s_i / μ))`, and simplify.
/-- The softmax maximizer attains the log-sum-exp value
`μ \log (\sum_i \exp (s_i / μ))`. -/
theorem entropyRegularizedSimplexObjective_softmax_eq_value
    (μ : PosReal) (s : EuclideanSpace ℝ (Fin (m : ℕ))) :
    entropyRegularizedSimplexObjective m μ s (entropySimplexSoftmax m μ s) =
      η μ s := by
  -- At the softmax point the weighted KL sum vanishes.
  have hgap : η μ s - entropyRegularizedSimplexObjective m μ s (entropySimplexSoftmax m μ s) = 0 := by
    rw [eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl,
      (softmax_weighted_kl_eq_zero_iff m μ s _).2 rfl, mul_zero]
  exact (sub_eq_zero.mp hgap).symm

end

namespace ReasLib.Analysis.Convex.EntropyRegularization

open InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (m : ℕ+)

/-- The affine score vector with coordinates `f_j + ⟪g_j, xBar - x_j⟫` on a real inner-product
space, with independently indexed values, vectors, and base points. -/
@[expose] def affineScores (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) : EuclideanSpace ℝ (Fin (m : ℕ)) :=
  (EuclideanSpace.equiv (Fin (m : ℕ)) ℝ).symm fun j ↦
    f j + inner ℝ (g j) (xBar - points j)

/-- Evaluating `affineScores` recovers the coordinate formula
`f_j + ⟪g_j, xBar - x_j⟫`. -/
@[simp] theorem affineScores_apply (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (j : Fin (m : ℕ)) :
    affineScores m xBar f g points j =
      f j + inner ℝ (g j) (xBar - points j) := by
  simp [affineScores]

/-- At positive temperature, evaluating the entropy-regularized simplex objective on affine scores gives
the entropy-smoothed affine formula without the additive constant `μ₂ log m`. -/
theorem affineSimplexObjective_apply
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    entropyRegularizedSimplexObjective m ⟨μ₂, hμ₂⟩
      (affineScores m xBar f g points) u =
        (∑ j : Fin (m : ℕ), u j * (f j + inner ℝ (g j) (xBar - points j))) -
          μ₂ * ∑ j : Fin (m : ℕ), u j * Real.log (u j) := by
  simp only [entropyRegularizedSimplexObjective_apply, affineScores_apply]

/-- At positive temperature, the softmax coordinates of the affine score vector are the
normalized exponentials `exp (s_j / μ₂) / \sum_l exp (s_l / μ₂)`. -/
theorem affineSimplexSoftmax_apply
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (j : Fin (m : ℕ)) :
    entropySimplexSoftmax m ⟨μ₂, hμ₂⟩ (affineScores m xBar f g points) j =
      Real.exp ((f j + inner ℝ (g j) (xBar - points j)) / μ₂) /
        ∑ l : Fin (m : ℕ), Real.exp ((f l + inner ℝ (g l) (xBar - points l)) / μ₂) := by
  simp only [entropySimplexSoftmax_apply, entropySimplexSoftmaxDenominator, affineScores_apply]

/-- At positive temperature, a simplex point maximizes the affine objective regularized by
normalized entropy exactly when it is the softmax point with coordinates
`exp (s_j / μ₂) / \sum_l exp (s_l / μ₂)`, where `s_j = f_j + ⟪g_j, xBar - x_j⟫`. -/
theorem affineSimplexObjective_isMaxOn_iff
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) (u : ↥(standardSimplex ℝ (Fin (m : ℕ)))) :
    IsMaxOn
        (fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦
          (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
            μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
        Set.univ u ↔
      u = entropySimplexSoftmax m ⟨μ₂, hμ₂⟩ (affineScores m xBar f g points) := by
  let μ : PosReal := ⟨μ₂, hμ₂⟩
  let s : EuclideanSpace ℝ (Fin (m : ℕ)) := affineScores m xBar f g points
  have hshift :
      IsMaxOn (fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦ entropyRegularizedSimplexObjective m μ s v - μ₂ * Real.log (m : ℝ))
        Set.univ u ↔
        IsMaxOn (entropyRegularizedSimplexObjective m μ s) Set.univ u := by
    simp only [isMaxOn_iff, sub_le_sub_iff_right]
  have hsource :
      (fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦
        (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
          μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j))) =
        fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦ entropyRegularizedSimplexObjective m μ s v - μ₂ * Real.log (m : ℝ) := by
    funext v
    rw [affineSimplexObjective_apply m hμ₂ xBar f g points v]
    ring
  rw [hsource, hshift]
  exact entropyRegularizedSimplexObjective_isMaxOn_iff m μ s u

/-- At positive temperature `μ₂`, the affine objective with scores
`s_j = f_j + ⟪g_j, xBar - x_j⟫` and normalized entropy penalty
`μ₂ (log m + ∑_j u_j log u_j)` attains its maximum on the standard simplex at the
softmax of the scores at temperature `μ₂`. Every maximizer equals this point, whose
coordinates are given by `affineSimplexSoftmax_apply`. -/
theorem affineSimplexObjective_hasUniqueMaximizer
    {μ₂ : ℝ} (hμ₂ : 0 < μ₂) (xBar : E) (f : Fin (m : ℕ) → ℝ)
    (g points : Fin (m : ℕ) → E) :
    IsMaxOn
        (fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦
          (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
            μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
        Set.univ
        (entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
          (affineScores m xBar f g points)) ∧
      ∀ u : ↥(standardSimplex ℝ (Fin (m : ℕ))),
        IsMaxOn
            (fun v : ↥(standardSimplex ℝ (Fin (m : ℕ))) ↦
              (∑ j : Fin (m : ℕ), v j * (f j + inner ℝ (g j) (xBar - points j))) -
                μ₂ * (Real.log (m : ℝ) + ∑ j : Fin (m : ℕ), v j * Real.log (v j)))
            Set.univ u →
          u = entropySimplexSoftmax m ⟨μ₂, hμ₂⟩
            (affineScores m xBar f g points) := by
  constructor
  · exact (affineSimplexObjective_isMaxOn_iff m hμ₂ xBar f g points
      (entropySimplexSoftmax m ⟨μ₂, hμ₂⟩ (affineScores m xBar f g points))).2 rfl
  · intro u hu
    exact (affineSimplexObjective_isMaxOn_iff m hμ₂ xBar f g points u).1 hu

end ReasLib.Analysis.Convex.EntropyRegularization

end

namespace ReasLib.Analysis.Convex

/-- In positive dimension the exponential normalizer is positive and the softmax
vector belongs to the standard simplex for every real temperature. -/
theorem sum_exp_div_pos_and_softmax_mem (m : ℕ) (μ : ℝ) (s : Fin m → ℝ) (hm : 0 < m) :
    let Z : ℝ := ∑ j : Fin m, Real.exp (s j / μ)
    0 < Z ∧ (fun j : Fin m => Real.exp (s j / μ) / Z) ∈ standardSimplex ℝ (Fin m) := by
  exact ⟨sum_exp_div_pos m μ s hm,
    @softmax_point_mem_stdSimplex m ⟨Nat.ne_of_gt hm⟩ (fun j => s j / μ)⟩

/-- The entropy-regularized objective at the softmax point equals `μ * log(∑ exp(s/μ))`. -/
theorem entropyObjective_softmax_eq_logSumExp (m : ℕ) (μ : ℝ) (s : Fin m → ℝ) (hm : 0 < m) (hμ : 0 < μ) :
    let Z : ℝ := ∑ j : Fin m, Real.exp (s j / μ)
    let uμ : Fin m → ℝ := fun j => Real.exp (s j / μ) / Z
    (∑ j, uμ j * s j) - μ * (∑ j, uμ j * Real.log (uμ j)) = μ * Real.log Z := by
  let dim : ℕ+ := ⟨m, hm⟩
  let temperature : PosReal := ⟨μ, hμ⟩
  let score : EuclideanSpace ℝ (Fin (dim : ℕ)) := WithLp.toLp 2 s
  have h := entropyRegularizedSimplexObjective_softmax_eq_value dim temperature score
  rw [entropyRegularizedSimplexObjective_apply, eta_apply] at h
  simpa only [entropySimplexSoftmax_apply, entropySimplexSoftmaxDenominator, score,
    WithLp.ofLp_toLp, temperature, dim] using! h

/-- Any point of the simplex achieves objective value at most the softmax value `μ * log(∑ exp(s/μ))`. -/
theorem entropyObjective_le_logSumExp (m : ℕ) (μ : ℝ) (s : Fin m → ℝ) (hm : 0 < m) (hμ : 0 < μ) :
    let Z : ℝ := ∑ j : Fin m, Real.exp (s j / μ)
    let _uμ : Fin m → ℝ := fun j => Real.exp (s j / μ) / Z
    ∀ v ∈ standardSimplex ℝ (Fin m),
      (∑ j, v j * s j) - μ * (∑ j, v j * Real.log (v j)) ≤ μ * Real.log Z := by
  let dim : ℕ+ := ⟨m, hm⟩
  let temperature : PosReal := ⟨μ, hμ⟩
  let score : EuclideanSpace ℝ (Fin (dim : ℕ)) := WithLp.toLp 2 s
  dsimp only
  intro v hv
  let softmax := entropySimplexSoftmax dim temperature score
  have hmax :=
    (entropyRegularizedSimplexObjective_isMaxOn_iff dim temperature score softmax).2 rfl
  have h := (isMaxOn_iff.mp hmax) ⟨v, hv⟩ (Set.mem_univ _)
  dsimp only [softmax] at h
  rw [entropyRegularizedSimplexObjective_softmax_eq_value,
    entropyRegularizedSimplexObjective_apply, eta_apply] at h
  simpa only [score, WithLp.ofLp_toLp, temperature, dim] using! h

/-- At positive temperature in positive dimension, the normalized exponential vector
is feasible and maximizes the entropy-regularized linear objective on the standard
simplex. The real supremum of the objective values is `μ * log (∑ j, exp (s j / μ))`. -/
theorem entropyObjective_softmax_maximizes (m : ℕ) (μ : ℝ) (s : Fin m → ℝ) (hm : 0 < m)
    (hμ : 0 < μ) :
    let Φμ : ℝ :=
      sSup
        ((fun u =>
            (∑ j, u j * s j) - μ * (∑ j, u j * Real.log (u j))) '' standardSimplex ℝ (Fin m))
    let uμ : Fin m → ℝ :=
      fun j => Real.exp (s j / μ) / (∑ l, Real.exp (s l / μ))
    uμ ∈ standardSimplex ℝ (Fin m) ∧
      (∀ v ∈ standardSimplex ℝ (Fin m),
        (∑ j, v j * s j) - μ * (∑ j, v j * Real.log (v j)) ≤
          (∑ j, uμ j * s j) - μ * (∑ j, uμ j * Real.log (uμ j))) ∧
      Φμ = μ * Real.log (∑ j, Real.exp (s j / μ)) := by
  dsimp
  let uμ : Fin m → ℝ := fun j => Real.exp (s j / μ) / ∑ l, Real.exp (s l / μ)
  let objective : (Fin m → ℝ) → ℝ :=
    fun u => (∑ j, u j * s j) - μ * (∑ j, u j * Real.log (u j))
  have hmem : uμ ∈ standardSimplex ℝ (Fin m) := (sum_exp_div_pos_and_softmax_mem m μ s hm).2
  have hvalue : objective uμ = μ * Real.log (∑ j, Real.exp (s j / μ)) :=
    entropyObjective_softmax_eq_logSumExp m μ s hm hμ
  have hupper : ∀ v ∈ standardSimplex ℝ (Fin m), objective v ≤ objective uμ := by
    intro v hv
    rw [hvalue]
    exact entropyObjective_le_logSumExp m μ s hm hμ v hv
  refine ⟨hmem, hupper, ?_⟩
  have hattains : objective uμ ∈ objective '' standardSimplex ℝ (Fin m) := ⟨uμ, hmem, rfl⟩
  have hbound : ∀ y ∈ objective '' standardSimplex ℝ (Fin m), y ≤ objective uμ := by
    rintro _ ⟨v, hv, rfl⟩
    exact hupper v hv
  calc
    sSup (objective '' standardSimplex ℝ (Fin m)) = objective uμ :=
      le_antisymm (csSup_le ⟨_, hattains⟩ hbound) (le_csSup ⟨_, hbound⟩ hattains)
    _ = μ * Real.log (∑ j, Real.exp (s j / μ)) := hvalue

end ReasLib.Analysis.Convex

end
