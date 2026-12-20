/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.OneStep
public import ReasLib.Probability.Kernel.MatrixAction
public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ProbabilityMassFunction.Binomial
import ReasLib.Algebra.Binomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete Wright–Fisher chain

For population size `N` and current allele count `i`, the next count has a
binomial law with `N` trials and success probability `i / N`. The allele
frequency is harmonic for this transition and gives a bounded martingale
along the chain. One step multiplies the expected value of `x * (1 - x)` by
`1 - 1 / N`, which forces the almost-sure frequency limit to lie in `{0, 1}`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

noncomputable section

universe u

namespace ProbabilityTheory

variable (N : ℕ+)

/-- The type-`A` gene frequency corresponding to the count state `i ∈ {0, ..., N}`. -/
@[expose] def wrightFrequency (i : Fin (N + 1)) : ℝ :=
  (i : ℝ) / N

/-- The nonnegative real parameter of a Wright transition row is at most one. -/
theorem wrightFrequency_le_one (i : Fin (N + 1)) :
    Real.toNNReal (wrightFrequency N i) ≤ 1 := by
  have hN : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  have hi_le : (i : ℝ) ≤ N := by
    exact_mod_cast Nat.le_of_lt_succ i.2
  have hfreq_le : wrightFrequency N i ≤ 1 := by
    calc
      wrightFrequency N i = (i : ℝ) / N := by rw [wrightFrequency]
      _ ≤ N / N := by
        exact div_le_div_of_nonneg_right hi_le hN.le
      _ = 1 := by
        field_simp [hN.ne']
  exact Real.toNNReal_le_one.2 hfreq_le

/-- Wright frequencies are nonnegative because counts are nonnegative. -/
theorem wrightFrequency_nonneg (i : Fin (N + 1)) :
    0 ≤ wrightFrequency N i := by
  -- Proof comment: the frequency is the nonnegative count `i` divided by the positive population
  -- size `N`.
  rw [wrightFrequency]
  positivity

/-- In the finite Wright–Fisher model with population size `N`, the next generation count
from a state with type-`A` frequency `x = i / N` has the binomial law
`binomial N x`. Its singleton masses give the one-step transition matrix on the finite state
space `Fin (N + 1)`. -/
@[expose] def wrightTransitionMatrix : Fin (N + 1) → Fin (N + 1) → ℝ≥0∞ :=
  fun i j ↦
    binomial (N : ℕ)
      ⟨wrightFrequency N i, wrightFrequency_nonneg N i,
        Real.toNNReal_le_one.mp (wrightFrequency_le_one N i)⟩ {(j : ℕ)}

/-- Expanding `wrightTransitionMatrix` gives the canonical binomial row law of Wright's model. -/
theorem wrightTransitionMatrix_apply (i j : Fin (N + 1)) :
    wrightTransitionMatrix N i j =
      binomial (N : ℕ)
        ⟨wrightFrequency N i, wrightFrequency_nonneg N i,
          Real.toNNReal_le_one.mp (wrightFrequency_le_one N i)⟩ {(j : ℕ)} :=
  rfl

/-- The Wright transition matrix is stochastic. -/
theorem wrightTransitionMatrix_isStochasticMatrix :
    IsStochasticMatrix (wrightTransitionMatrix N) := by
  intro i
  let p : I :=
    ⟨wrightFrequency N i, wrightFrequency_nonneg N i,
      Real.toNNReal_le_one.mp (wrightFrequency_le_one N i)⟩
  change (∑' j : Fin (N + 1), binomial (N : ℕ) p {(j : ℕ)}) = 1
  rw [tsum_fintype,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ binomial (N : ℕ) p {k}) (N + 1),
    Nat.range_succ_eq_Iic]
  have h : binomial (N : ℕ) p Set.univ = 1 := measure_univ
  rw [binomial_eq_sum_dirac, Measure.finsetSum_apply] at h
  simpa only [binomial_singleton, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using h

/-- The binomial transition rows of the Wright–Fisher model define a Markov kernel. -/
instance instIsMarkovKernelWrightTransitionMatrix :
    IsMarkovKernel (discreteMatrixKernel (wrightTransitionMatrix N)) :=
  discreteMatrixKernel_isMarkovKernel _ (wrightTransitionMatrix_isStochasticMatrix N)

/-- The Wright frequency has bounded range on the finite state space. -/
theorem wrightFrequency_isBounded :
    Bornology.IsBounded (Set.range (wrightFrequency N)) := by
  exact (Set.toFinite _).isBounded

/-- The real-form binomial mass is nonnegative on the unit interval. -/
private lemma binomialMassReal_nonneg (n k : ℕ) {x : NNReal} (hx : x ≤ 1) :
    0 ≤ (Nat.choose n k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - k) := by
  have hchoose_nonneg : 0 ≤ (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.zero_le (Nat.choose n k)
  have hx_nonneg : 0 ≤ (x : ℝ) := by
    exact_mod_cast x.2
  have hone_sub_nonneg : 0 ≤ 1 - (x : ℝ) := by
    exact sub_nonneg.mpr (show (x : ℝ) ≤ 1 by exact_mod_cast hx)
  -- Proof comment: each factor in the real binomial mass is nonnegative on `x ∈ [0, 1]`.
  exact mul_nonneg
    (mul_nonneg hchoose_nonneg (pow_nonneg hx_nonneg k))
    (pow_nonneg hone_sub_nonneg (n - k))

/-- One Wright transition preserves the expected gene frequency. -/
lemma wrightFrequencyMeanStep (i : Fin (N + 1)) :
    (∑' y : Fin (N + 1), (wrightTransitionMatrix N i y).toReal * wrightFrequency N y) =
      wrightFrequency N i := by
  rw [tsum_fintype]
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast N.ne_zero
  set x : NNReal := Real.toNNReal (wrightFrequency N i)
  have hx : x ≤ 1 := by
    simpa [x] using wrightFrequency_le_one N i
  have hx_nonneg : 0 ≤ wrightFrequency N i := by
    exact wrightFrequency_nonneg N i
  have hx_real : (x : ℝ) = wrightFrequency N i := by
    simp [x, Real.toNNReal_of_nonneg hx_nonneg]
  have hrewrite :
      (∑ b : Fin (N + 1), (wrightTransitionMatrix N i b).toReal * wrightFrequency N b) =
        ∑ b : Fin (N + 1),
          ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) *
            ((b : ℝ) / N) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hprob :
        (wrightTransitionMatrix N i b).toReal =
          (Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ)) := by
      have hbin :
          wrightTransitionMatrix N i b =
            ENNReal.ofReal
              ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) := by
        rw [wrightTransitionMatrix_apply, binomial_singleton, hx_real]
      have hbin_nonneg :
          0 ≤ (Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ)) := by
        -- Proof comment: rewrite the pmf mass through `ENNReal.toReal_ofReal` using the shared
        -- binomial nonnegativity bridge.
        exact binomialMassReal_nonneg N (b : ℕ) hx
      rw [hbin, ENNReal.toReal_ofReal hbin_nonneg]
    have hfreq :
        wrightFrequency N b = (b : ℝ) / N := by
      rw [wrightFrequency]
    rw [hprob, hfreq]
  calc
    ∑ b : Fin (N + 1), (wrightTransitionMatrix N i b).toReal * wrightFrequency N b
      = ∑ b : Fin (N + 1),
          ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) *
            ((b : ℝ) / N) := hrewrite
    _ = Finset.sum (Finset.range (N + 1))
          (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) * ((k : ℝ) / N)) := by
            simpa using
              (Fin.sum_univ_eq_sum_range
                (fun k : ℕ ↦
                  ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                    ((k : ℝ) / N)) (N + 1))
    _ = (1 / N : ℝ) *
          Finset.sum (Finset.range (N + 1))
            (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) * (k : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [div_eq_mul_inv]
            ring
    _ = (1 / N : ℝ) * (x * N) := by
          rw [ReasLib.sum_range_binomial_weight_mul N (x : ℝ)]
    _ = (x : ℝ) := by
          field_simp [hN]
    _ = wrightFrequency N i := by
          simpa [hx_real] using hx_real

/-- The Wright frequency is harmonic for the Wright transition matrix. -/
theorem wrightFrequency_isHarmonic :
    IsHarmonic (discreteMatrixKernel (wrightTransitionMatrix N)) (wrightFrequency N) := by
  exact (isHarmonic_discreteMatrixKernel_iff_tsum (wrightTransitionMatrix N)
    (wrightTransitionMatrix_isStochasticMatrix N) (wrightFrequency N)).2
    (fun i ↦ ⟨Summable.of_finite, wrightFrequencyMeanStep N i⟩)

/-- The Wright frequency defect at count `i` is `x * (1 - x)`, where `x = i / N`. -/
@[expose] def wrightFrequencyDefect (i : Fin (N + 1)) : ℝ :=
  wrightFrequency N i * (1 - wrightFrequency N i)

/-- One Wright transition multiplies the expected defect polynomial by
`1 - 1 / N`. -/
lemma wrightEndpointDefectStep (i : Fin (N + 1)) :
    (∑' y : Fin (N + 1), (wrightTransitionMatrix N i y).toReal * wrightFrequencyDefect N y) =
      (1 - 1 / (N : ℝ)) * wrightFrequencyDefect N i := by
  rw [tsum_fintype]
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast N.ne_zero
  set x : NNReal := Real.toNNReal (wrightFrequency N i)
  have hx : x ≤ 1 := by
    simpa [x] using wrightFrequency_le_one N i
  have hx_nonneg : 0 ≤ wrightFrequency N i := by
    exact wrightFrequency_nonneg N i
  have hx_real : (x : ℝ) = wrightFrequency N i := by
    simp [x, Real.toNNReal_of_nonneg hx_nonneg]
  have hrewrite :
      (∑ b : Fin (N + 1), (wrightTransitionMatrix N i b).toReal * wrightFrequencyDefect N b) =
        ∑ b : Fin (N + 1),
          ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) *
            (((b : ℝ) / N) * (1 - (b : ℝ) / N)) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hprob :
        (wrightTransitionMatrix N i b).toReal =
          (Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ)) := by
      have hbin :
          wrightTransitionMatrix N i b =
            ENNReal.ofReal
              ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) := by
        rw [wrightTransitionMatrix_apply, binomial_singleton, hx_real]
      have hbin_nonneg :
          0 ≤ (Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ)) := by
        -- Proof comment: the same nonnegativity bridge handles the second-moment normalization.
        exact binomialMassReal_nonneg N (b : ℕ) hx
      rw [hbin, ENNReal.toReal_ofReal hbin_nonneg]
    have hfreq :
        wrightFrequency N b = (b : ℝ) / N := by
      rw [wrightFrequency]
    rw [hprob, wrightFrequencyDefect, hfreq]
  calc
    ∑ b : Fin (N + 1), (wrightTransitionMatrix N i b).toReal * wrightFrequencyDefect N b
      = ∑ b : Fin (N + 1),
          ((Nat.choose N b : ℝ) * (x : ℝ) ^ (b : ℕ) * (1 - (x : ℝ)) ^ (N - (b : ℕ))) *
            (((b : ℝ) / N) * (1 - (b : ℝ) / N)) := hrewrite
    _ = Finset.sum (Finset.range (N + 1))
          (fun k ↦
            ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
              (((k : ℝ) / N) * (1 - (k : ℝ) / N))) := by
            simpa using
              (Fin.sum_univ_eq_sum_range
                (fun k : ℕ ↦
                  ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                    (((k : ℝ) / N) * (1 - (k : ℝ) / N))) (N + 1))
    _ = (1 / N : ℝ) *
          Finset.sum (Finset.range (N + 1))
            (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) * (k : ℝ))
          - (1 / (N : ℝ) ^ 2) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                (k : ℝ) ^ 2) := by
            have hfirst :
                Finset.sum (Finset.range (N + 1))
                  (fun k ↦
                    ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                      ((k : ℝ) / N)) =
                  (1 / N : ℝ) *
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (k : ℝ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  rw [div_eq_mul_inv]
                  ring
            have hsecond :
                Finset.sum (Finset.range (N + 1))
                  (fun k ↦
                    ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                      (((k : ℝ) / N) ^ 2)) =
                  (1 / (N : ℝ) ^ 2) *
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (k : ℝ) ^ 2) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  field_simp [hN]
            calc
              Finset.sum (Finset.range (N + 1))
                  (fun k ↦
                    ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                      (((k : ℝ) / N) * (1 - (k : ℝ) / N)))
                  =
                  Finset.sum (Finset.range (N + 1))
                    (fun k ↦
                      ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        ((k : ℝ) / N) -
                      ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (((k : ℝ) / N) ^ 2)) := by
                    refine Finset.sum_congr rfl ?_
                    intro k hk
                    ring
              _ =
                  Finset.sum (Finset.range (N + 1))
                    (fun k ↦
                      ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        ((k : ℝ) / N))
                    -
                  Finset.sum (Finset.range (N + 1))
                    (fun k ↦
                      ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (((k : ℝ) / N) ^ 2)) := by
                    rw [Finset.sum_sub_distrib]
              _ = (1 / N : ℝ) *
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (k : ℝ))
                  -
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦
                        ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                          (((k : ℝ) / N) ^ 2)) := by
                    rw [hfirst]
              _ = (1 / N : ℝ) *
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                        (k : ℝ))
                  -
                    (1 / (N : ℝ) ^ 2) *
                      Finset.sum (Finset.range (N + 1))
                        (fun k ↦ ((Nat.choose N k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (N - k)) *
                          (k : ℝ) ^ 2) := by
                    rw [hsecond]
    _ = (1 / N : ℝ) * (x * N) -
          (1 / (N : ℝ) ^ 2) * ((x * N) ^ 2 + x * (1 - x) * N) := by
            rw [ReasLib.sum_range_binomial_weight_mul N (x : ℝ),
              ReasLib.sum_range_binomial_weight_mul_sq N (x : ℝ)]
    _ = (1 - 1 / (N : ℝ)) * (x : ℝ) * (1 - (x : ℝ)) := by
          field_simp [hN]
          ring
    _ = (1 - 1 / (N : ℝ)) * wrightFrequencyDefect N i := by
          rw [wrightFrequencyDefect, ← hx_real]
          ring

/-- The `n`-step Wright kernel contracts the defect polynomial by the
geometric factor `(1 - 1 / N)^n`. -/
private theorem wrightEndpointDefectKernelIntegral (i : Fin (N + 1)) (n : ℕ) :
    ∫ y, wrightFrequencyDefect N y
      ∂((discreteMatrixKernel (wrightTransitionMatrix N) ^ n) i) =
      (1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i := by
  let κ : Kernel (Fin (N + 1)) (Fin (N + 1)) := discreteMatrixKernel (wrightTransitionMatrix N)
  induction n with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity kernel, so the integral collapses to
      -- evaluation at the starting state.
      simp [pow_zero]
      change ∫ y, wrightFrequencyDefect N y ∂Kernel.id i = wrightFrequencyDefect N i
      rw [Kernel.id_apply, integral_dirac]
  | succ n ihn =>
      have hint :
          Integrable (wrightFrequencyDefect N) (((κ) ∘ₖ (κ ^ n)) i) := by
        -- Proof comment: the composite law is supported on the finite state space
        -- `Fin (N + 1)`, so every real-valued function is integrable.
        exact Integrable.of_finite (μ := ((κ ∘ₖ (κ ^ n)) i)) (f := wrightFrequencyDefect N)
      have hstep :
          ∀ x : Fin (N + 1),
            ∫ y, wrightFrequencyDefect N y ∂κ x =
              (1 - 1 / (N : ℝ)) * wrightFrequencyDefect N x := by
        intro x
        change ∫ y, wrightFrequencyDefect N y
          ∂discreteMatrixKernel (wrightTransitionMatrix N) x = _
        rw [integral_discreteMatrixKernel_eq_tsum (wrightTransitionMatrix N)
          (wrightTransitionMatrix_isStochasticMatrix N) (wrightFrequencyDefect N) x
          Summable.of_finite]
        exact wrightEndpointDefectStep N x
      -- Proof comment: rewrite the `(n + 1)`-step law in the composition order used by
      -- `Kernel.integral_comp`, then apply the one-step defect contraction inside the outer
      -- integral.
      calc
        ∫ y, wrightFrequencyDefect N y
            ∂((discreteMatrixKernel (wrightTransitionMatrix N) ^ (n + 1)) i)
          = ∫ x, ∫ y, wrightFrequencyDefect N y ∂κ x ∂((κ ^ n) i) := by
              rw [pow_succ']
              change (∫ y, wrightFrequencyDefect N y ∂(κ ∘ₖ (κ ^ n)) i) = _
              exact ProbabilityTheory.Kernel.integral_comp (η := κ) (κ := κ ^ n) (a := i) hint
        _ = ∫ x, (1 - 1 / (N : ℝ)) * wrightFrequencyDefect N x ∂((κ ^ n) i) := by
              refine integral_congr_ae ?_
              exact ae_of_all _ hstep
        _ = (1 - 1 / (N : ℝ)) *
              ∫ x, wrightFrequencyDefect N x ∂((κ ^ n) i) := by
              rw [integral_const_mul]
        _ = (1 - 1 / (N : ℝ)) *
              ((1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i) := by
              rw [ihn]
        _ = (1 - 1 / (N : ℝ)) ^ (n + 1) * wrightFrequencyDefect N i := by
              rw [pow_succ']
              ring

section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Fin (N + 1) → ProbabilityMeasure Ω}
variable {X : ℕ → Ω → Fin (N + 1)}
variable [hReal : IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (wrightTransitionMatrix N) ^ n) P X]

/-- Bounded range makes each sampled Wright frequency integrable under
the realization measure `(P i : Measure Ω)`. -/
private lemma integrableWrightFrequencyProcess
    (i : Fin (N + 1)) :
    ∀ n, Integrable (fun ω ↦ wrightFrequency N (X n ω)) (P i : Measure Ω) := by
  intro n
  obtain ⟨R, hR⟩ := (wrightFrequency_isBounded N).exists_norm_le
  refine Integrable.mono' (integrable_const R) ?_ ?_
  · change AEStronglyMeasurable (fun ω ↦ wrightFrequency N (X n ω)) (P i : Measure Ω)
    exact ((Measurable.of_discrete : Measurable (wrightFrequency N)).comp
      (hReal.measurable_process n)).aestronglyMeasurable
  · filter_upwards with ω
    simpa using hR (wrightFrequency N (X n ω)) ⟨X n ω, rfl⟩

/-- Integrating the next-step Wright frequency over an
`processFiltration X n`-measurable set agrees with integrating the current-step frequency. -/
lemma wrightFrequencySetIntegralSuccEq
    (i : Fin (N + 1)) (n : ℕ) {s : Set Ω} (hs_meas : MeasurableSet[processFiltration X n] s) :
    ∫ ω in s, wrightFrequency N (X (n + 1) ω) ∂(P i : Measure Ω) =
      ∫ ω in s, wrightFrequency N (X n ω) ∂(P i : Measure Ω) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ wrightFrequency N (X n ω)
  let μ : Measure Ω := (P i : Measure Ω)
  let ν : Measure (Fin (N + 1)) := ((μ.restrict s).map (X n))
  have hs_history : MeasurableSet[generatedFiltrationSpace X n] s := by
    rw [processFiltration_apply] at hs_meas
    exact hs_meas.2
  have hrestricted :
      ((μ.restrict s).map (X (n + 1))) =
        (discreteMatrixKernel (wrightTransitionMatrix N)) ∘ₘ ν := by
    refine restrictMap_succ_eq_kernelComp_of_oneStep
      (discreteMatrixKernel (wrightTransitionMatrix N)) P X hReal.measurable_process ?_
      i n hs_history
    intro x A hA k
    simpa only [Nat.add_comm 1 k, pow_one] using hReal.markov_property x hA k 1
  rcases (isHarmonic_iff (p := discreteMatrixKernel (wrightTransitionMatrix N))
      (f := wrightFrequency N)).mp (wrightFrequency_isHarmonic N) with ⟨_, hharmonic⟩
  have hcurrent_int : Integrable (wrightFrequency N) ν := by
    -- Proof comment: boundedness of the Wright frequency gives integrability after restricting to
    -- the current-history event and pushing forward along `X n`.
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict s) (f := X n) (g := wrightFrequency N)
        (Measurable.of_discrete.aestronglyMeasurable)
        (hReal.measurable_process n).aemeasurable).2 <|
        (integrableWrightFrequencyProcess (N := N) (P := P) (X := X) i n).restrict
  have hnext_int : Integrable (wrightFrequency N) (((μ.restrict s).map (X (n + 1)))) := by
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict s) (f := X (n + 1)) (g := wrightFrequency N)
        (Measurable.of_discrete.aestronglyMeasurable)
        (hReal.measurable_process (n + 1)).aemeasurable).2 <|
        (integrableWrightFrequencyProcess (N := N) (P := P) (X := X) i (n + 1)).restrict
  have hcomp_int :
      Integrable (wrightFrequency N)
        ((discreteMatrixKernel (wrightTransitionMatrix N)) ∘ₘ ν) := by
    -- Proof comment: the restricted next-step law already agrees with the one-step Wright kernel
    -- applied to the restricted current-state law.
    rw [← hrestricted]
    exact hnext_int
  have hcurrent_map :
      ∫ y, wrightFrequency N y ∂ν = ∫ ω in s, M n ω ∂μ := by
    change ∫ y, wrightFrequency N y ∂((μ.restrict s).map (X n)) =
      ∫ ω, wrightFrequency N (X n ω) ∂(μ.restrict s)
    rw [MeasureTheory.integral_map (hReal.measurable_process n).aemeasurable
      hcurrent_int.aestronglyMeasurable]
  have hnext_map :
      ∫ y, wrightFrequency N y ∂(((μ.restrict s).map (X (n + 1)))) =
        ∫ ω in s, M (n + 1) ω ∂μ := by
    change ∫ y, wrightFrequency N y ∂((μ.restrict s).map (X (n + 1))) =
      ∫ ω, wrightFrequency N (X (n + 1) ω) ∂(μ.restrict s)
    rw [MeasureTheory.integral_map (hReal.measurable_process (n + 1)).aemeasurable
      hnext_int.aestronglyMeasurable]
  have hcomp_integral :
      ∫ y, wrightFrequency N y ∂((μ.restrict s).map (X (n + 1))) =
        ∫ y, ∫ z, wrightFrequency N z ∂discreteMatrixKernel (wrightTransitionMatrix N) y ∂ν := by
    rw [hrestricted]
    calc
      ∫ y, wrightFrequency N y ∂((discreteMatrixKernel (wrightTransitionMatrix N)) ∘ₘ ν)
          =
            ∫ y, wrightFrequency N y
              ∂((discreteMatrixKernel (wrightTransitionMatrix N) ∘ₖ
                ProbabilityTheory.Kernel.const Unit ν) ()) := by
              rw [ProbabilityTheory.Kernel.comp_const, ProbabilityTheory.Kernel.const_apply]
      _ = ∫ y, ∫ z, wrightFrequency N z ∂discreteMatrixKernel (wrightTransitionMatrix N) y ∂ν := by
            exact
              ProbabilityTheory.Kernel.integral_comp
                (η := discreteMatrixKernel (wrightTransitionMatrix N))
                (κ := ProbabilityTheory.Kernel.const Unit ν)
                (a := ()) <| by
                  rw [ProbabilityTheory.Kernel.comp_const, ProbabilityTheory.Kernel.const_apply]
                  exact hcomp_int
  have hharmonic_integral :
      ∫ y, ∫ z, wrightFrequency N z ∂discreteMatrixKernel (wrightTransitionMatrix N) y ∂ν =
        ∫ y, wrightFrequency N y ∂ν := by
    refine MeasureTheory.integral_congr_ae ?_
    exact Filter.Eventually.of_forall fun y ↦ (hharmonic y).symm
  -- Proof comment: rewrite the restricted next-step law as a kernel average over the current
  -- state and collapse that average using harmonicity of the frequency observable.
  calc
    ∫ ω in s, M (n + 1) ω ∂μ
        = ∫ y, wrightFrequency N y ∂(((μ.restrict s).map (X (n + 1)))) := hnext_map.symm
    _ = ∫ y, ∫ z, wrightFrequency N z ∂discreteMatrixKernel (wrightTransitionMatrix N) y ∂ν := by
          exact hcomp_integral
    _ = ∫ y, wrightFrequency N y ∂ν := hharmonic_integral
    _ = ∫ ω in s, M n ω ∂μ := hcurrent_map

/-- For any realization of Wright's model, the gene-frequency process is a martingale. -/
theorem wrightFrequency_martingale
    (i : Fin (N + 1)) :
    Martingale (fun n ω ↦ wrightFrequency N (X n ω)) (processFiltration X) (P i : Measure Ω) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ wrightFrequency N (X n ω)
  let μ : Measure Ω := (P i : Measure Ω)
  have hX_meas : ∀ n : ℕ, Measurable (X n) :=
    hReal.measurable_process
  have hX_adapted : Adapted (processFiltration X) X := by
    intro n
    -- Proof comment: the time-`n` Wright state is one of the generators of the natural
    -- filtration.
    refine measurable_iff_comap_le.2 ?_
    rw [processFiltration_apply]
    exact le_inf (measurable_iff_comap_le.1 (hX_meas n)) <| by
      refine le_iSup_of_le n ?_
      refine le_iSup_of_le le_rfl ?_
      exact le_rfl
  have hM_stronglyAdapted : StronglyAdapted (processFiltration X) M := by
    have hM_adapted : Adapted (processFiltration X) M := by
      intro n
      exact (Measurable.of_discrete : Measurable (wrightFrequency N)).comp (hX_adapted n)
    intro n
    -- Proof comment: composing the adapted state process with the discrete Wright frequency keeps
    -- the process strongly adapted.
    simpa using (hM_adapted.stronglyAdapted n)
  have hM_integrable : ∀ n, Integrable (M n) μ :=
    integrableWrightFrequencyProcess (N := N) (P := P) (X := X) i
  -- Proof comment: the one-step set-integral identity is exactly the martingale constructor
  -- hypothesis.
  exact MeasureTheory.martingale_of_setIntegral_eq_succ hM_stronglyAdapted hM_integrable
    (fun n s hs ↦ (wrightFrequencySetIntegralSuccEq (N := N) (P := P) (X := X) i n hs).symm)

/-- The Wright frequency process converges almost surely to its canonical martingale limit. -/
theorem wrightFrequency_ae_tendsto_limitProcess
    (i : Fin (N + 1)) :
    ∀ᵐ ω ∂(P i : Measure Ω),
      Tendsto (fun n ↦ wrightFrequency N (X n ω)) atTop
        (nhds (Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
          (processFiltration X) (P i : Measure Ω) ω)) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ wrightFrequency N (X n ω)
  refine (wrightFrequency_martingale (N := N) (P := P) (X := X) i).submartingale
    |>.ae_tendsto_limitProcess (R := (1 : NNReal)) fun n ↦ ?_
  show eLpNorm (M n) 1 (P i : Measure Ω) ≤ (1 : ℝ≥0∞)
  have hbound : ∀ᵐ ω ∂(P i : Measure Ω), ‖M n ω‖ ≤ (1 : ℝ) := by
    filter_upwards with ω
    have hnonneg : 0 ≤ M n ω := by
      change 0 ≤ wrightFrequency N (X n ω)
      rw [wrightFrequency]
      positivity
    have hle : M n ω ≤ 1 := by
      exact Real.toNNReal_le_one.1 (wrightFrequency_le_one N (X n ω))
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  have hLp :
      eLpNorm (M n) 1 (P i : Measure Ω) ≤
        (P i : Measure Ω) Set.univ ^ ((1 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal 1 :=
    eLpNorm_le_of_ae_bound (f := M n) (μ := (P i : Measure Ω)) (p := 1) (C := 1)
      (integrableWrightFrequencyProcess (N := N) (P := P) (X := X) i n).aestronglyMeasurable
      hbound
  simpa using hLp

/-- The `n`-time expectation of the defect polynomial is the geometric
decay given by the `n`-step Wright kernel. -/
lemma wrightEndpointDefectIntegralAtTime
    (i : Fin (N + 1)) (n : ℕ) :
    ∫ ω, wrightFrequencyDefect N (X n ω) ∂(P i : Measure Ω) =
      (1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i := by
  calc
    ∫ ω, wrightFrequencyDefect N (X n ω) ∂(P i : Measure Ω)
        = ∫ y, wrightFrequencyDefect N y ∂((P i : Measure Ω).map (X n)) := by
            symm
            exact MeasureTheory.integral_map
              ((hReal.measurable_process n).aemeasurable)
              ((Measurable.of_discrete : Measurable (wrightFrequencyDefect N)).aestronglyMeasurable)
    _ = ∫ y, wrightFrequencyDefect N y
          ∂((discreteMatrixKernel (wrightTransitionMatrix N) ^ n) i) := by
            rw [hReal.transition_eq i n]
    _ = (1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i := by
          exact wrightEndpointDefectKernelIntegral N i n

/-- The canonical martingale limit stays in the closed unit interval
almost surely. -/
lemma wrightLimitProcess_ae_memUnitInterval
    (i : Fin (N + 1)) :
    ∀ᵐ ω ∂(P i : Measure Ω),
      Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
        (processFiltration X) (P i : Measure Ω) ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [wrightFrequency_ae_tendsto_limitProcess (N := N) (P := P) (X := X) i] with ω hω
  refine isClosed_Icc.mem_of_tendsto hω ?_
  exact Filter.Eventually.of_forall fun n ↦ by
    constructor
    · change 0 ≤ wrightFrequency N (X n ω)
      rw [wrightFrequency]
      positivity
    · exact Real.toNNReal_le_one.1 (wrightFrequency_le_one N (X n ω))

/-- The defect polynomial of the martingale limit has zero integral. -/
lemma wrightEndpointDefectLimitIntegralEqZero
    (i : Fin (N + 1)) :
    ∫ ω,
      Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
          (processFiltration X) (P i : Measure Ω) ω *
        (1 - Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
          (processFiltration X) (P i : Measure Ω) ω) ∂(P i : Measure Ω) = 0 := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ wrightFrequency N (X n ω)
  let μ : Measure Ω := (P i : Measure Ω)
  let L : Ω → ℝ := Filtration.limitProcess M (processFiltration X) μ
  let g : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hF_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ g (M n ω)) μ := by
    intro n
    exact hg_cont.comp_aestronglyMeasurable
      (integrableWrightFrequencyProcess (N := N) (P := P) (X := X) i n).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖g (M n ω)‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards with ω
    have h0 : 0 ≤ M n ω := by
      change 0 ≤ wrightFrequency N (X n ω)
      rw [wrightFrequency]
      positivity
    have h1 : M n ω ≤ 1 := by
      exact Real.toNNReal_le_one.1 (wrightFrequency_le_one N (X n ω))
    have hnonneg : 0 ≤ g (M n ω) := by
      dsimp [g]
      exact mul_nonneg h0 (sub_nonneg.mpr h1)
    have hle : g (M n ω) ≤ 1 := by
      dsimp [g]
      nlinarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  have hlim :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g (M n ω)) atTop (nhds (g (L ω))) := by
    filter_upwards [wrightFrequency_ae_tendsto_limitProcess (N := N) (P := P) (X := X) i] with ω hω
    exact hg_cont.continuousAt.tendsto.comp hω
  have hIntegralTendsto :
      Tendsto (fun n ↦ ∫ ω, g (M n ω) ∂μ) atTop (nhds (∫ ω, g (L ω) ∂μ)) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ (1 : ℝ)) hF_meas (integrable_const (1 : ℝ)) hbound hlim
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  have hfactor_nonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    have hN_ge_one : (1 : ℝ) ≤ N := by
      exact_mod_cast N.pos
    have hdiv_le : (1 : ℝ) / N ≤ 1 := by
      simpa [one_div] using (inv_le_one_of_one_le₀ hN_ge_one)
    linarith
  have hfactor_abs_lt : |1 - 1 / (N : ℝ)| < 1 := by
    rw [abs_of_nonneg hfactor_nonneg]
    have hdiv_pos : (0 : ℝ) < 1 / (N : ℝ) := by
      positivity
    linarith
  have hFormulaTendsto :
      Tendsto (fun n ↦ ∫ ω, g (M n ω) ∂μ) atTop (nhds 0) := by
    have hpow :
        Tendsto (fun n : ℕ ↦ (1 - 1 / (N : ℝ)) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hfactor_abs_lt
    have hEq :
        (fun n ↦ ∫ ω, g (M n ω) ∂μ) =
          fun n : ℕ ↦ (1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i := by
      funext n
      change ∫ ω, wrightFrequency N (X n ω) * (1 - wrightFrequency N (X n ω)) ∂μ =
          (1 - 1 / (N : ℝ)) ^ n * wrightFrequencyDefect N i
      simpa [g, wrightFrequencyDefect] using
        wrightEndpointDefectIntegralAtTime (N := N) (P := P) (X := X) i n
    rw [hEq]
    simpa using hpow.mul tendsto_const_nhds
  have hzero :
      ∫ ω, g (L ω) ∂μ = 0 := by
    exact tendsto_nhds_unique hIntegralTendsto hFormulaTendsto
  simpa [L, g] using hzero

/-- The canonical almost-sure limit of Wright's frequency martingale takes values in `{0, 1}`. -/
theorem wrightFrequency_limitProcess_ae_mem_endpoints
    (i : Fin (N + 1)) :
    ∀ᵐ ω ∂(P i : Measure Ω),
      Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
        (processFiltration X) (P i : Measure Ω) ω ∈ ({0, 1} : Set ℝ) := by
  let μ : Measure Ω := (P i : Measure Ω)
  let L : Ω → ℝ := Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω)) (processFiltration X) μ
  change ∀ᵐ ω ∂μ, L ω ∈ ({0, 1} : Set ℝ)
  have hL_mem : ∀ᵐ ω ∂μ, L ω ∈ Set.Icc (0 : ℝ) 1 :=
    wrightLimitProcess_ae_memUnitInterval (N := N) (P := P) (X := X) i
  have hL_sm : StronglyMeasurable[mΩ] L := Filtration.stronglyMeasurable_limit_process'
  have hL_meas : AEStronglyMeasurable L μ := hL_sm.aestronglyMeasurable
  have hOneSub_meas : AEStronglyMeasurable (fun ω ↦ (1 : ℝ) - L ω) μ :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℝ)) μ).sub hL_meas
  have hDefect_meas : AEStronglyMeasurable (fun ω ↦ L ω * (1 - L ω)) μ :=
    hL_meas.mul hOneSub_meas
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ L ω * (1 - L ω) := by
    filter_upwards [hL_mem] with ω hω
    exact mul_nonneg hω.1 (sub_nonneg.mpr hω.2)
  have hL_integrable : Integrable (fun ω ↦ L ω * (1 - L ω)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hDefect_meas ?_
    filter_upwards [hL_mem] with ω hω
    have hnonnegω : 0 ≤ L ω * (1 - L ω) := mul_nonneg hω.1 (sub_nonneg.mpr hω.2)
    have hleω : L ω * (1 - L ω) ≤ 1 := by
      nlinarith [sq_nonneg (L ω - 1 / 2)]
    have hL_abs : |L ω| = L ω := abs_of_nonneg hω.1
    have hOneSub_abs : |1 - L ω| = 1 - L ω := abs_of_nonneg (sub_nonneg.mpr hω.2)
    simpa [Real.norm_eq_abs, abs_mul, hL_abs, hOneSub_abs] using hleω
  have hzero_ae : (fun ω ↦ L ω * (1 - L ω)) =ᵐ[μ] 0 := by
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (f := fun ω ↦ L ω * (1 - L ω)) hnonneg hL_integrable).mp
      (wrightEndpointDefectLimitIntegralEqZero (N := N) (P := P) (X := X) i)
  filter_upwards [hzero_ae] with ω hω_zero
  have hEq : L ω * (1 - L ω) = 0 := by
    simpa using hω_zero
  rcases mul_eq_zero.mp hEq with hleft | hright
  · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (Or.inl hleft : L ω = 0 ∨ L ω = 1)
  · have hone : L ω = 1 := by
      linarith
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (Or.inr hone : L ω = 0 ∨ L ω = 1)

/-- Under each starting law of a Wright–Fisher realization, the type-`A` gene frequency
converges almost surely to its canonical martingale limit, which almost surely takes only
the absorbing values `0` and `1`. -/
theorem wrightFrequency_ae_tendsto_zero_or_one
    (i : Fin (N + 1)) :
    (∀ᵐ ω ∂(P i : Measure Ω),
      Tendsto (fun n ↦ wrightFrequency N (X n ω)) atTop
        (nhds (Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
          (processFiltration X) (P i : Measure Ω) ω))) ∧
      (∀ᵐ ω ∂(P i : Measure Ω),
        Filtration.limitProcess (fun n ω ↦ wrightFrequency N (X n ω))
        (processFiltration X) (P i : Measure Ω) ω ∈ ({0, 1} : Set ℝ)) := by
  exact ⟨wrightFrequency_ae_tendsto_limitProcess (N := N) (P := P) (X := X) i,
    wrightFrequency_limitProcess_ae_mem_endpoints (N := N) (P := P) (X := X) i⟩

end

end ProbabilityTheory
