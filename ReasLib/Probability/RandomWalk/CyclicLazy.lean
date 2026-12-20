/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.Probability.Kernel.Period
public import ReasLib.Probability.TransitionMatrix
public import ReasLib.MeasureTheory.Measure.TotalVariation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Irreducible
public import ReasLib.Probability.PMF.Uniform
import ReasLib.Analysis.Fourier.CyclicModes
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lazy walk on a finite cycle

At each step the walk on `Fin N` moves to the cyclic successor with probability
`r` and holds with probability `1 - r`. The chain is irreducible and aperiodic
on a nonempty cycle, and the uniform law is invariant.

For a cycle of length at least two, the discrete Fourier expansion bounds
convergence in total variation from any initial law by a constant times a
power of the largest modulus of a nonconstant Fourier mode. The module gives
that modulus explicitly in terms of `r` and `sin (π / N)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory ZMod

noncomputable section

namespace ProbabilityTheory.CyclicLazyWalk

private theorem fin_pos {N : ℕ} (i : Fin N) : 0 < N :=
  lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.succ_le_of_lt i.2)

private theorem pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < N :=
  lt_of_lt_of_le (by decide : 0 < 2) hN

/-- The transition matrix of the cyclic lazy walk on `Fin N`: from `i` the chain jumps to the
cyclic successor `finRotate N i` with probability `r` and stays put with probability `1 - r`. The
sum form handles the degenerate one-point cycle as well. -/
@[expose] def transitionMatrix (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Fin N → Fin N → ℝ≥0∞ :=
  fun i j ↦
    (if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
      (if j = i then ENNReal.ofReal (1 - (r : ℝ)) else 0)

/-- The Markov kernel associated with the cyclic lazy walk transition matrix. -/
abbrev kernel (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : Kernel (Fin N) (Fin N) :=
  discreteMatrixKernel (transitionMatrix N r)

/-- The uniform probability distribution on the finite cyclic state space `Fin N`. -/
@[expose] def uniformDistribution (N : ℕ) (hN : 0 < N) : ProbabilityMeasure (Fin N) :=
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  ⟨(PMF.uniformOnFintype (Fin N)).toMeasure, inferInstance⟩

/-- The explicit spectral radius of the largest nontrivial Fourier mode of the cyclic lazy walk. -/
@[expose] def exponentialRate (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) : ℝ :=
  if _ : N ≤ 1 then 0 else Real.sqrt (1 - 4 * r * (1 - r) * Real.sin (Real.pi / N) ^ 2)

/-- The Fourier eigenvalue attached to the mode `k` of the cyclic lazy
walk on `Fin N`. -/
private def fourierEigenvalue
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (k : Fin N) : ℂ :=
  ((1 - (r : ℝ)) : ℂ) +
    ((r : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) / N) : ℝ) * Complex.I)

/-- The squared modulus of the Fourier eigenvalue is the standard
trigonometric expression `1 - 4 r (1 - r) sin(π k / N)^2`. -/
private theorem fourierEigenvalue_normSq
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (k : Fin N) :
    Complex.normSq (fourierEigenvalue N r k) =
      1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 := by
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / N
  let φ : ℝ := Real.pi * (k : ℝ) / N
  have hθ : θ = 2 * φ := by
    simp [θ, φ]
    ring
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    simpa [add_comm] using (Real.sin_sq_add_cos_sq θ)
  have heig :
      fourierEigenvalue N r k =
        (((1 - (r : ℝ)) : ℂ) + ((r : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) := by
    simp [fourierEigenvalue, θ]
  have hre : (Complex.exp (θ * Complex.I)).re = Real.cos θ := by
    simp
  have him : (Complex.exp (θ * Complex.I)).im = Real.sin θ := by
    simp
  -- Proof comment: compute the real and imaginary parts of the eigenvalue explicitly, then reduce
  -- the resulting norm square using `cos (2 φ) = 1 - 2 sin φ^2`.
  calc
    Complex.normSq (fourierEigenvalue N r k)
      = (((1 - (r : ℝ)) + (r : ℝ) * Real.cos θ) ^ 2 + ((r : ℝ) * Real.sin θ) ^ 2) := by
          rw [heig, Complex.normSq_apply]
          simp [hre, him]
          ring
    _ = (1 - (r : ℝ)) ^ 2 + (r : ℝ) ^ 2 + 2 * (r : ℝ) * (1 - (r : ℝ)) * Real.cos θ := by
          linear_combination (r : ℝ) ^ 2 * htrig
    _ = (1 - (r : ℝ)) ^ 2 + (r : ℝ) ^ 2 +
          2 * (r : ℝ) * (1 - (r : ℝ)) * (1 - 2 * Real.sin φ ^ 2) := by
          rw [hθ, Real.cos_two_mul_eq_one_sub]
    _ = 1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin φ ^ 2 := by
          ring
    _ = 1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi * (k : ℝ) / N) ^ 2 := by
          simp [φ]

/-- The cyclic lazy walk matrix is the sum of the jump-to-successor and hold contributions. -/
theorem transitionMatrix_apply
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (i j : Fin N) :
    transitionMatrix N r i j =
      (if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
        (if j = i then ENNReal.ofReal (1 - (r : ℝ)) else 0) := rfl

/-- Evaluating the cyclic lazy walk kernel at a singleton recovers the corresponding matrix entry.
-/
theorem kernel_apply_singleton
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (i j : Fin N) :
    kernel N r i {j} = transitionMatrix N r i j :=
  discreteMatrixKernel_apply_singleton (transitionMatrix N r) j i

/-- The cyclic lazy walk transition matrix is stochastic. -/
theorem transitionMatrix_isStochastic
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) :
    IsStochasticMatrix (transitionMatrix N r) := by
  intro i
  -- Proof comment: the row sum splits into the jump contribution and the hold contribution, and
  -- each is concentrated on exactly one state.
  rw [tsum_fintype]
  simp_rw [transitionMatrix_apply]
  rw [Finset.sum_add_distrib]
  have hsucc :
      ∑ y : Fin N, (if y = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) =
        ENNReal.ofReal (r : ℝ) := by
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun y : Fin N ↦ if y = finRotate N i then ENNReal.ofReal (r : ℝ) else 0)
        (finRotate N i) (Finset.mem_univ _) (by
          intro y _ hy
          exact if_neg hy))
  have hstay :
      ∑ y : Fin N, (if y = i then ENNReal.ofReal (1 - (r : ℝ)) else 0) =
        ENNReal.ofReal (1 - (r : ℝ)) := by
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun y : Fin N ↦ if y = i then ENNReal.ofReal (1 - (r : ℝ)) else 0)
        i (Finset.mem_univ _) (by
          intro y _ hy
          exact if_neg hy))
  calc
    (∑ y : Fin N, if y = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
        (∑ y : Fin N, if y = i then ENNReal.ofReal (1 - (r : ℝ)) else 0) =
      ENNReal.ofReal (r : ℝ) + ENNReal.ofReal (1 - (r : ℝ)) := by rw [hsucc, hstay]
    _ = 1 := by
      rw [← ENNReal.ofReal_add]
      · norm_num
      · exact le_of_lt r.2.1
      · linarith [r.2.2]

/-- The cyclic lazy walk kernel is Markov. -/
instance instIsMarkovKernel
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (kernel N r) := by
  simpa [kernel] using
    (discreteMatrixKernel_isMarkovKernel
      (transitionMatrix N r)
      (transitionMatrix_isStochastic N r))

/-- The deterministic all-forward path has positive mass after every
number of steps. -/
private theorem forwardIterate_pos
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) :
    ∀ n : ℕ, ∀ i : Fin N,
      0 < ((kernel N r) ^ n) i {((finRotate N)^[n]) i} :=
  fun n ↦ by
    induction n with
    | zero =>
        intro i
        -- Proof comment: at time `0` the kernel is the identity, so the start state already
        -- carries mass `1`.
        rw [pow_zero]
        change 0 < (Kernel.id : Kernel (Fin N) (Fin N)) i {i}
        simp [Kernel.id_apply]
    | succ n ih =>
        intro i
        -- Proof comment: expand the `(n + 1)`-step kernel by Chapman-Kolmogorov and keep the
        -- contribution from the deterministic forward predecessor `((finRotate N)^[n]) i`.
        rw [Kernel.pow_succ_apply_eq_lintegral (kernel N r) n i
          (measurableSet_singleton (((finRotate N)^[n + 1]) i))]
        rw [MeasureTheory.lintegral_fintype]
        let y : Fin N := ((finRotate N)^[n]) i
        have hy_pos :
            0 < (kernel N r ^ n) i {y} := by
          simpa [y] using ih i
        have hstep_pos :
            0 < kernel N r y {((finRotate N)^[n + 1]) i} := by
          have hr_pos : 0 < ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_pos.mpr r.2.1
          have hkernel :
              kernel N r y {((finRotate N)^[n + 1]) i} =
                transitionMatrix N r y (((finRotate N)^[n + 1]) i) :=
            kernel_apply_singleton N r y (((finRotate N)^[n + 1]) i)
          have hs :
              ((finRotate N)^[n + 1]) i = finRotate N y := by
            simpa [y] using (Function.iterate_succ_apply' (f := finRotate N) n i)
          have hle :
              ENNReal.ofReal (r : ℝ) ≤
                transitionMatrix N r y (((finRotate N)^[n + 1]) i) := by
            rw [transitionMatrix_apply]
            by_cases hfix : ((finRotate N)^[n + 1]) i = ((finRotate N)^[n]) i
            · rw [ite_eq_left hs, ite_eq_left hfix]
              exact le_add_of_nonneg_right bot_le
            · rw [ite_eq_left hs, ite_eq_right hfix]
              simp
          rw [hkernel]
          exact lt_of_lt_of_le hr_pos hle
        have hterm_pos :
            0 <
              kernel N r y {((finRotate N)^[n + 1]) i} *
                ((kernel N r ^ n) i) {y} :=
          ENNReal.mul_pos hstep_pos.ne' hy_pos.ne'
        have hsum_pos :
            0 <
              ∑ u : Fin N,
                kernel N r u {((finRotate N)^[n + 1]) i} *
                  ((kernel N r ^ n) i) {u} := by
          refine lt_of_lt_of_le hterm_pos ?_
          simpa using
            (Finset.single_le_sum
              (f := fun u : Fin N ↦
                kernel N r u {((finRotate N)^[n + 1]) i} *
                  ((kernel N r ^ n) i) {u})
              (fun _ _ ↦ by positivity)
              (Finset.mem_univ y))
        simpa [y]
          using hsum_pos

/-- Every state is reached from every starting point in finitely many
steps with positive probability. -/
private theorem positiveSingletonReachability
    (N : ℕ) (hN : 0 < N) (r : Set.Ioo (0 : ℝ) 1) (i j : Fin N) :
    ∃ n : ℕ, 0 < ((kernel N r) ^ n) i {j} := by
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  -- Proof comment: moving forward `(j - i).1` times lands exactly at `j`, so the positive
  -- all-forward path from the previous lemma gives the required singleton mass.
  refine ⟨(j - i).1, ?_⟩
  have hiterate : ((finRotate N)^[((j - i).1)]) i = j := by
    rw [← finCycle_eq_finRotate_iterate (k := j - i)]
    simp
  simpa [hiterate] using
    forwardIterate_pos N r ((j - i).1) i

/-- The cyclic lazy walk is irreducible as soon as the forward jump probability is positive. -/
theorem isIrreducible
    (N : ℕ) (hN : 0 < N) (r : Set.Ioo (0 : ℝ) 1) :
    Kernel.IsIrreducible (Measure.count : Measure (Fin N)) (kernel N r) := by
  classical
  constructor
  intro A hA hApos x
  -- Proof comment: a positive counting-mass set contains a point; reaching that singleton is
  -- enough because singleton mass is monotone under set inclusion.
  obtain ⟨y, hyA⟩ : A.Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (μ := Measure.count) (ne_of_gt hApos)
  rcases positiveSingletonReachability N hN r x y with ⟨n, hn⟩
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  exact measure_mono (Set.singleton_subset_iff.mpr hyA)

/-- On a nonempty finite cycle, the lazy walk is irreducible with respect to counting measure. -/
instance instIsIrreducible (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) :
    Kernel.IsIrreducible (Measure.count : Measure (Fin N)) (kernel N r) :=
  isIrreducible N (Nat.pos_of_ne_zero (NeZero.ne N)) r

/-- The positive holding probability makes the cyclic lazy walk aperiodic. -/
theorem isAperiodic
    (N : ℕ) (_hN : 0 < N) (r : Set.Ioo (0 : ℝ) 1) :
    IsAperiodic (kernel N r) := by
  intro i
  -- Proof comment: the one-step holding move gives a positive return time `1`, so the only
  -- possible period is `1`.
  have hself : 1 ∈ positiveTransitionStepSet (kernel N r) i i := by
    rw [mem_positiveTransitionStepSet_iff]
    have hstay : 0 < ENNReal.ofReal (1 - (r : ℝ)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr r.2.2)
    have hle :
        ENNReal.ofReal (1 - (r : ℝ)) ≤ kernel N r i {i} := by
      rw [kernel_apply_singleton]
      by_cases hfi : i = finRotate N i
      · have :
            ENNReal.ofReal (1 - (r : ℝ)) ≤
              ENNReal.ofReal (r : ℝ) + ENNReal.ofReal (1 - (r : ℝ)) :=
          le_add_of_nonneg_left bot_le
        rw [transitionMatrix_apply]
        rw [ite_eq_left hfi, ite_eq_left rfl]
        exact this
      · rw [transitionMatrix_apply, ite_eq_right hfi, ite_eq_left rfl, zero_add]
    simpa [pow_one] using lt_of_lt_of_le hstay hle
  exact Nat.dvd_one.mp
    (statePeriod_dvd_of_mem_positiveTransitionStepSet (kernel N r) i hself)

/-- The uniform invariant distribution assigns mass `N⁻¹` to each singleton of `Fin N`. -/
theorem uniformDistribution_apply_singleton
    (N : ℕ) (i : Fin N) :
    (uniformDistribution N (Nat.zero_lt_of_lt i.isLt) : Measure (Fin N)) {i} =
      (N : ℝ≥0∞)⁻¹ := by
  let _ : NeZero N := ⟨Nat.ne_of_gt (fin_pos i)⟩
  -- Proof comment: unfold the uniform distribution and evaluate the underlying PMF on the
  -- singleton `{i}`.
  change ((PMF.uniformOnFintype (Fin N)).toMeasure) {i} = (N : ℝ≥0∞)⁻¹
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformOnFintype_apply]
  simp [Fintype.card_fin]

/-- Every column of the cyclic lazy walk transition matrix has total
mass `1`, so the matrix is doubly stochastic on the finite cycle. -/
private theorem transitionMatrix_columnSum
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (j : Fin N) :
    ∑ i : Fin N, transitionMatrix N r i j = 1 := by
  -- Proof comment: the incoming mass at `j` consists of the predecessor jump and the holding
  -- mass at `j` itself.
  simp_rw [transitionMatrix_apply]
  rw [Finset.sum_add_distrib]
  have hpred :
      ∑ i : Fin N, (if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) =
        ENNReal.ofReal (r : ℝ) := by
    have hsum :=
      Finset.sum_eq_single_of_mem
        (f := fun i : Fin N ↦ if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0)
        ((finRotate N).symm j) (Finset.mem_univ _) (by
          intro i _ hi
          by_cases hij : j = finRotate N i
          · exfalso
            apply hi
            exact ((finRotate N).symm_apply_eq.mpr hij).symm
          · exact ite_eq_right hij)
    rw [(finRotate N).apply_symm_apply, ite_eq_left rfl] at hsum
    exact hsum
  have hstay :
      ∑ i : Fin N, (if j = i then ENNReal.ofReal (1 - (r : ℝ)) else 0) =
        ENNReal.ofReal (1 - (r : ℝ)) := by
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun i : Fin N ↦ if j = i then ENNReal.ofReal (1 - (r : ℝ)) else 0)
        j (Finset.mem_univ _) (by
          intro i _ hi
          exact if_neg (Ne.symm hi)))
  calc
    (∑ i : Fin N, if j = finRotate N i then ENNReal.ofReal (r : ℝ) else 0) +
        (∑ i : Fin N, if j = i then ENNReal.ofReal (1 - (r : ℝ)) else 0) =
      ENNReal.ofReal (r : ℝ) + ENNReal.ofReal (1 - (r : ℝ)) := by rw [hpred, hstay]
    _ = 1 := by
      rw [← ENNReal.ofReal_add]
      · norm_num
      · exact le_of_lt r.2.1
      · linarith [r.2.2]

/-- The uniform distribution on `Fin N` is invariant for the cyclic lazy walk. -/
theorem uniformDistribution_isInvariant
    (N : ℕ) (hN : 0 < N) (r : Set.Ioo (0 : ℝ) 1) :
    Kernel.Invariant (kernel N r)
      (uniformDistribution N hN : Measure (Fin N)) := by
  apply (discreteMatrixKernel_invariant_iff (transitionMatrix N r) _).mpr
  intro j
  rw [tsum_fintype]
  have hunif (i : Fin N) :
      (uniformDistribution N hN : Measure (Fin N)) {i} = (N : ℝ≥0∞)⁻¹ :=
    uniformDistribution_apply_singleton N i
  simp_rw [hunif, ← Finset.mul_sum, transitionMatrix_columnSum, mul_one]

/-- The explicit spectral rate of the cyclic lazy walk is strictly smaller than `1` in the
nontrivial lazy regime. -/
theorem exponentialRate_lt_one
    (N : ℕ) (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) :
    exponentialRate N r < 1 := by
  have hNpos : 0 < N := pos_of_two_le hN
  have hnot : ¬ N ≤ 1 := by omega
  have hNreal_pos : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hone_lt_N : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N from lt_of_lt_of_le (by decide : 1 < 2) hN)
  have hpi_div_pos : 0 < Real.pi / N := by
    exact div_pos Real.pi_pos hNreal_pos
  have hpi_div_lt_pi : Real.pi / N < Real.pi := by
    exact (div_lt_iff₀ hNreal_pos).2 (by simpa using mul_lt_mul_of_pos_left hone_lt_N Real.pi_pos)
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_div_pos hpi_div_lt_pi
  have hsin_sq_pos : 0 < Real.sin (Real.pi / N) ^ 2 := by
    exact pow_pos hsin_pos 2
  have hcoeff_pos : 0 < 4 * (r : ℝ) * (1 - (r : ℝ)) := by
    exact mul_pos (mul_pos (by norm_num) r.2.1) (sub_pos.mpr r.2.2)
  have hweight_pos : 0 < 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 := by
    exact mul_pos hcoeff_pos hsin_sq_pos
  have hweight_le_one : 4 * (r : ℝ) * (1 - (r : ℝ)) ≤ 1 := by
    nlinarith [sq_nonneg (2 * (r : ℝ) - 1)]
  have hsin_sq_le_one : Real.sin (Real.pi / N) ^ 2 ≤ 1 := by
    have hsin_mem : Real.sin (Real.pi / N) ∈ Set.Icc (-1 : ℝ) 1 :=
      Real.sin_mem_Icc (Real.pi / N)
    simpa using (pow_le_pow_left₀ hsin_pos.le hsin_mem.2 2)
  have hrad_nonneg :
      0 ≤ 1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 := by
    have hmul_le_one :
        4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 ≤ 1 := by
      simpa using mul_le_mul hweight_le_one hsin_sq_le_one (sq_nonneg _) zero_le_one
    nlinarith
  have hrad_lt_one :
      1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 < 1 := by
    nlinarith
  have hsqrt_lt_one :
      Real.sqrt (1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2) < 1 := by
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2) :=
      Real.sqrt_nonneg _
    have hsq :
        (Real.sqrt (1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2)) ^ 2 =
          1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 := by
      rw [Real.sq_sqrt hrad_nonneg]
    nlinarith
  -- Proof comment: for `N ≥ 2` the `if` branch defining the rate is the explicit square root,
  -- and the preceding bounds put that square root strictly below `1`.
  simpa [exponentialRate, hnot] using hsqrt_lt_one

/-- For `N ≥ 2`, the declared exponential rate is given by the
explicit square-root branch. -/
theorem exponentialRate_eq_sqrt
    (N : ℕ) (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) :
    exponentialRate N r =
      Real.sqrt (1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2) := by
  have hnot : ¬ N ≤ 1 := by omega
  -- Proof comment: the lower bound `2 ≤ N` rules out the degenerate `if` branch in the
  -- definition of the rate, so only the explicit square-root formula remains.
  simp [exponentialRate, hnot]

/-- The explicit rate is always nonnegative. -/
theorem exponentialRate_nonneg
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) :
    0 ≤ exponentialRate N r := by
  by_cases hN : N ≤ 1
  · -- Proof comment: on the small-state branch the rate is defined to be `0`.
    simp [exponentialRate, hN]
  · -- Proof comment: otherwise the rate is a square root, hence nonnegative.
    simp [exponentialRate, hN, Real.sqrt_nonneg]

/-- Every power of the explicit rate is nonnegative. -/
private theorem exponentialRate_pow_nonneg
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (exponentialRate N r) ^ n := by
  -- Proof comment: powers preserve nonnegativity once the base rate is known to be nonnegative.
  exact pow_nonneg (exponentialRate_nonneg N r) n

/-- Every nonzero Fourier mode has sine square at least that of the
first mode. -/
private theorem sinSq_firstMode_le
    (N : ℕ) (hN : 2 ≤ N) {k : Fin N} (hk : (k : ℕ) ≠ 0) :
    Real.sin (Real.pi / N) ^ 2 ≤ Real.sin (Real.pi * (k : ℝ) / N) ^ 2 := by
  have hNpos : 0 < N := pos_of_two_le hN
  have hNreal_pos : 0 < (N : ℝ) := by
    exact_mod_cast hNpos
  have hone_lt_N : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N from lt_of_lt_of_le (by decide : 1 < 2) hN)
  have hk_pos : 0 < (k : ℕ) := by
    exact Nat.pos_iff_ne_zero.mpr hk
  have hk_one_le : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hk_pos
  let t : ℝ := Real.pi * (k : ℝ) / N
  have hpi_div_pos : 0 < Real.pi / N := by
    exact div_pos Real.pi_pos hNreal_pos
  have hpi_div_lt_pi : Real.pi / N < Real.pi := by
    exact (div_lt_iff₀ hNreal_pos).2 (by simpa using mul_lt_mul_of_pos_left hone_lt_N Real.pi_pos)
  have hsin_first_nonneg : 0 ≤ Real.sin (Real.pi / N) := by
    exact le_of_lt (Real.sin_pos_of_pos_of_lt_pi hpi_div_pos hpi_div_lt_pi)
  have hk_real_lt_N : (k : ℝ) < N := by
    exact_mod_cast k.2
  have ht_lower : Real.pi / N ≤ t := by
    dsimp [t]
    have hmul : Real.pi * (1 : ℝ) ≤ Real.pi * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_one_le Real.pi_pos.le
    exact div_le_div_of_nonneg_right (by simpa using hmul) hNreal_pos.le
  have ht_upper :
      t ≤ Real.pi - Real.pi / N := by
    dsimp [t]
    refine (div_le_iff₀ hNreal_pos).2 ?_
    have hk_nat_le : (k : ℕ) ≤ N - 1 := Nat.le_pred_of_lt k.2
    have hk_le' : (k : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
      nlinarith
    have hmul : Real.pi * (k : ℝ) ≤ Real.pi * ((N : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hk_le (le_of_lt Real.pi_pos)
    have hrewrite : (Real.pi - Real.pi / N) * N = Real.pi * ((N : ℝ) - 1) := by
      field_simp [ne_of_gt hNreal_pos]
    rwa [hrewrite]
  by_cases ht_half : t ≤ Real.pi / 2
  · -- Proof comment: on the first half of the circle, `sin` is monotone, so the first mode is
    -- the smallest nonzero one.
    have hsin_le :
        Real.sin (Real.pi / N) ≤ Real.sin t := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · exact ht_half
      · exact ht_lower
    exact pow_le_pow_left₀ hsin_first_nonneg hsin_le 2
  · -- Proof comment: on the second half of the circle, reflect across `π / 2` and use
    -- `sin (π - t) = sin t` to return to the monotone branch.
    let u : ℝ := Real.pi - t
    have hu_lower : Real.pi / N ≤ u := by
      dsimp [u]
      linarith
    have hu_upper : u ≤ Real.pi / 2 := by
      dsimp [u]
      linarith
    have hsin_le :
        Real.sin (Real.pi / N) ≤ Real.sin u := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · exact hu_upper
      · exact hu_lower
    have hsin_eq : Real.sin u = Real.sin t := by
      simp [u, Real.sin_pi_sub]
    rw [← hsin_eq]
    exact pow_le_pow_left₀ hsin_first_nonneg hsin_le 2

/-- Every nontrivial Fourier eigenvalue is bounded by the declared
spectral rate. -/
private theorem fourierEigenvalue_norm_le_rate
    (N : ℕ) (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) {k : Fin N} (hk : (k : ℕ) ≠ 0) :
    ‖fourierEigenvalue N r k‖ ≤ exponentialRate N r := by
  let oneMode : Fin N := ⟨1, by omega⟩
  have hcoeff_nonneg : 0 ≤ 4 * (r : ℝ) * (1 - (r : ℝ)) := by
    exact mul_nonneg (mul_nonneg (by norm_num) r.2.1.le) (sub_nonneg.mpr r.2.2.le)
  have hsinSq :
      Real.sin (Real.pi / N) ^ 2 ≤ Real.sin (Real.pi * (k : ℝ) / N) ^ 2 :=
    sinSq_firstMode_le N hN hk
  have hrad_nonneg :
      0 ≤ 1 - 4 * (r : ℝ) * (1 - (r : ℝ)) * Real.sin (Real.pi / N) ^ 2 := by
    simpa [fourierEigenvalue_normSq, oneMode] using
      (Complex.normSq_nonneg (fourierEigenvalue N r oneMode))
  have hnormSq_le :
      Complex.normSq (fourierEigenvalue N r k) ≤
        (exponentialRate N r) ^ 2 := by
    rw [fourierEigenvalue_normSq, exponentialRate_eq_sqrt N hN r,
      Real.sq_sqrt hrad_nonneg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsinSq hcoeff_nonneg) 1
  have hsq :
      ‖fourierEigenvalue N r k‖ ^ 2 ≤
        (exponentialRate N r) ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hnormSq_le
  exact (sq_le_sq₀ (norm_nonneg _) (exponentialRate_nonneg N r)).mp hsq

/-- The uniform invariant law stays fixed under every power of the
cyclic lazy walk kernel. -/
private theorem uniformDistribution_pow_comp_eq_self
    (N : ℕ) (hN : 0 < N) (r : Set.Ioo (0 : ℝ) 1) :
    ∀ n : ℕ,
      ((kernel N r) ^ n) ∘ₘ
          (uniformDistribution N hN : Measure (Fin N)) =
        (uniformDistribution N hN : Measure (Fin N)) := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the zero-th power is the identity kernel, so it fixes every measure.
      rw [pow_zero]
      exact Measure.id_comp
  | succ n ih =>
      -- Proof comment: rewrite the `(n + 1)`-step law through composition, then use the one-step
      -- invariance of the uniform law followed by the induction hypothesis.
      calc
        ((kernel N r) ^ (n + 1)) ∘ₘ
            (uniformDistribution N hN : Measure (Fin N)) =
          ((kernel N r) ^ n) ∘ₘ
            ((kernel N r) ∘ₘ
              (uniformDistribution N hN : Measure (Fin N))) := by
              rw [Kernel.pow_add, pow_one]
              exact
                (MeasureTheory.Measure.comp_assoc
                  (μ := (uniformDistribution N hN : Measure (Fin N)))
                  (κ := kernel N r)
                  (η := (kernel N r) ^ n)).symm
      _ = ((kernel N r) ^ n) ∘ₘ
            (uniformDistribution N hN : Measure (Fin N)) := by
              exact congrArg (fun ν : Measure (Fin N) ↦ (kernel N r ^ n) ∘ₘ ν)
                (uniformDistribution_isInvariant N hN r)
      _ = (uniformDistribution N hN : Measure (Fin N)) := ih

/-- The singleton masses of the invariant distribution do not depend
on which proof of `0 < N` is used to build the uniform law. -/
private theorem uniformDistribution_apply_singleton_of_pos
    (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformDistribution N hN : Measure (Fin N)) {i} =
      (N : ℝ≥0∞)⁻¹ := by
  -- Proof comment: the construction of the uniform law only uses `hN` to supply `NeZero N`, so
  -- the singleton-mass formula from the canonical proof specializes unchanged.
  simpa [uniformDistribution] using
    uniformDistribution_apply_singleton N i

/-- The real singleton mass of the invariant distribution is `N⁻¹`.
-/
private theorem uniformDistribution_realSingleton_eq_inv
    (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ((uniformDistribution N hN : Measure (Fin N)).real {j}) = (N : ℝ)⁻¹ := by
  -- Proof comment: convert the previously established singleton formula from `ℝ≥0∞` to `ℝ`.
  rw [measureReal_def, uniformDistribution_apply_singleton_of_pos N hN j,
    ENNReal.toReal_inv]
  simp

/-- The `n`-step law started from `x`, reindexed along
`Fin N ≃ ZMod N` and viewed as a complex-valued row function. -/
private def row
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x : Fin N) (n : ℕ) :
    ZMod N → ℂ :=
  fun z ↦ ((((kernel N r ^ n) x).real {(ZMod.finEquiv N).symm z} : ℝ) : ℂ)

/-- Subtracting `1` on `ZMod N` matches the predecessor under
`finRotate`. -/
private theorem row_predecessor
    (N : ℕ) [NeZero N] (z : ZMod N) :
    (ZMod.finEquiv N).symm (z - 1) =
      (finRotate N).symm ((ZMod.finEquiv N).symm z) := by
  -- Proof comment: transport the predecessor identity through `ZMod.finEquiv N` and use the
  -- canonical `Fin` predecessor formula for `finRotate`.
  apply (ZMod.finEquiv N).injective
  simp

/-- The reindexed time-zero row is the Dirac mass at the starting
state. -/
private theorem row_zero
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x : Fin N) (z : ZMod N) :
    row N r x 0 z =
      if z = (ZMod.finEquiv N) x then 1 else 0 := by
  -- Proof comment: the zero-th kernel iterate is the identity kernel, so only the starting state
  -- contributes to the singleton mass.
  by_cases hz : z = (ZMod.finEquiv N) x
  · subst hz
    have hid : ((1 : Kernel (Fin N) (Fin N)) x) = Measure.dirac x := by
      exact Kernel.id_apply x
    rw [row, pow_zero, hid, measureReal_def]
    simp
  · have hxz : (ZMod.finEquiv N).symm z ≠ x := by
      intro h
      apply hz
      simpa using congrArg (ZMod.finEquiv N) h
    have hid : ((1 : Kernel (Fin N) (Fin N)) x) = Measure.dirac x := by
      exact Kernel.id_apply x
    rw [row, pow_zero, hid, measureReal_def]
    simp [hz, hxz]

/-- Translating a row function by `-1` multiplies its discrete Fourier
transform by the standard character at `-k`. -/
private theorem dft_subOne
    (N : ℕ) [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (fun z ↦ Φ (z - 1)) k = ZMod.stdAddChar (-k) * 𝓕 Φ k := by
  -- Proof comment: reindex the DFT sum by `z ↦ z + 1`, then peel off the extra character factor.
  simp only [ZMod.dft_apply, smul_eq_mul]
  calc
    ∑ z : ZMod N, ZMod.stdAddChar (-(z * k)) * Φ (z - 1)
      = ∑ z : ZMod N, ZMod.stdAddChar (-((z + 1) * k)) * Φ z := by
          refine Fintype.sum_equiv (Equiv.addRight (-1 : ZMod N)) _ _ ?_
          intro z
          simp [sub_eq_add_neg, add_left_comm, add_comm]
    _ = ∑ z : ZMod N, ZMod.stdAddChar (-k) * (ZMod.stdAddChar (-(z * k)) * Φ z) := by
          refine Finset.sum_congr rfl ?_
          intro z hz
          have hchar :
              ZMod.stdAddChar (-((z + 1) * k)) =
                ZMod.stdAddChar (-k) * ZMod.stdAddChar (-(z * k)) := by
            calc
              ZMod.stdAddChar (-((z + 1) * k))
                  = ZMod.stdAddChar (-(z * k) + -k) := by
                      congr 1
                      rw [add_mul, one_mul]
                      abel
              _ = ZMod.stdAddChar (-(z * k)) * ZMod.stdAddChar (-k) := by
                      rw [AddChar.map_add_eq_mul]
              _ = ZMod.stdAddChar (-k) * ZMod.stdAddChar (-(z * k)) := by
                      rw [mul_comm]
          rw [hchar]
          simp [mul_assoc]
    _ = ZMod.stdAddChar (-k) * ∑ z : ZMod N, ZMod.stdAddChar (-(z * k)) * Φ z := by
          rw [Finset.mul_sum]

/-- The singleton mass at time `n + 1` is the sum of the holding
mass at `j` and the predecessor jump mass into `j`. -/
theorem singletonMass_succ_real
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    (((kernel N r ^ (n + 1)) x).real {j}) =
      (1 - (r : ℝ)) * (((kernel N r ^ n) x).real {j}) +
        (r : ℝ) * (((kernel N r ^ n) x).real {(finRotate N).symm j}) := by
  let μn : Measure (Fin N) := (kernel N r ^ n) x
  -- Proof comment: expand the `(n + 1)`-step singleton mass by Chapman-Kolmogorov and collapse
  -- the finite sum to the only two states that can enter `j`.
  rw [measureReal_def, Kernel.pow_succ_apply_eq_lintegral (kernel N r) n x
    (measurableSet_singleton j)]
  rw [MeasureTheory.lintegral_fintype]
  simp_rw [kernel_apply_singleton, transitionMatrix_apply, add_mul]
  rw [Finset.sum_add_distrib]
  have hjump :
      ∑ y : Fin N,
          (if j = finRotate N y then ENNReal.ofReal (r : ℝ) else 0) * μn {y} =
        ENNReal.ofReal (r : ℝ) * μn {(finRotate N).symm j} := by
    have hsum :=
      Finset.sum_eq_single_of_mem
        (f := fun y : Fin N ↦
          (if j = finRotate N y then ENNReal.ofReal (r : ℝ) else 0) * μn {y})
        ((finRotate N).symm j) (Finset.mem_univ _) (by
          intro y _ hy
          have hij : j ≠ finRotate N y := by
            intro h
            apply hy
            exact ((finRotate N).symm_apply_eq.mpr h).symm
          rw [ite_eq_right hij, zero_mul])
    rw [(finRotate N).apply_symm_apply, ite_eq_left rfl] at hsum
    exact hsum
  have hstay :
      ∑ y : Fin N,
          (if j = y then ENNReal.ofReal (1 - (r : ℝ)) else 0) * μn {y} =
        ENNReal.ofReal (1 - (r : ℝ)) * μn {j} := by
    simpa [μn] using
      (Finset.sum_eq_single_of_mem
        (f := fun y : Fin N ↦
          (if j = y then ENNReal.ofReal (1 - (r : ℝ)) else 0) * μn {y})
        j (Finset.mem_univ _) (by
          intro y _ hy
          have hne : j ≠ y := by simpa [eq_comm] using hy
          simp [hne]))
  have hstay_finite :
      ENNReal.ofReal (1 - (r : ℝ)) * μn {j} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μn _)
  have hjump_finite :
      ENNReal.ofReal (r : ℝ) * μn {(finRotate N).symm j} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μn _)
  rw [hjump, hstay, add_comm]
  simp only [ENNReal.toReal_add hstay_finite hjump_finite, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal r.2.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2.le),
    measureReal_def, μn]

/-- After reindexing `Fin N ≃ ZMod N`, the singleton-mass recursion
becomes a translation recursion on the row function. -/
private theorem row_reindexed_succ
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x : Fin N) (n : ℕ) (z : ZMod N) :
    row N r x (n + 1) z =
      ((1 - (r : ℝ)) : ℂ) * row N r x n z +
        ((r : ℝ) : ℂ) * row N r x n (z - 1) := by
  have hmass :=
    congrArg (fun t : ℝ ↦ (t : ℂ))
      (singletonMass_succ_real N r x ((ZMod.finEquiv N).symm z) n)
  -- Proof comment: convert the real singleton recursion to `ℂ` and rewrite the predecessor index
  -- using the `Fin N ≃ ZMod N` compatibility from `row_predecessor`.
  simpa [row, row_predecessor, mul_assoc, mul_left_comm, mul_comm]
    using hmass

/-- Casting the natural value of the canonical `Fin N` representative back to `ZMod N`
recovers the original residue class. -/
private theorem zmodFinEquivSymmNatCast_eq
    (N : ℕ) [NeZero N] (k : ZMod N) :
    ((((ZMod.finEquiv N).symm k : Fin N) : ℕ) : ZMod N) = k := by
  -- Proof comment: `ZMod.finEquiv` is definitionally the identity in the positive-modulus case, so
  -- the canonical `Fin N` representative reduces to `k.val` and `ZMod.natCast_zmod_val` closes the
  -- transport.
  cases N with
  | zero =>
      cases NeZero.ne 0 rfl
  | succ n =>
      -- Proof comment: in the positive-modulus branch, `ZMod.finEquiv` is `RingEquiv.refl`, so
      -- the transported representative is exactly `k.val`.
      change ((k.val : ZMod (n + 1)) = k)
      exact ZMod.natCast_zmod_val k

/-- `ZMod.stdAddChar (-k)` can be rewritten using the canonical `Fin N`
representative of `-k`. -/
private theorem stdAddChar_finEquivNeg
    (N : ℕ) [NeZero N] (k : ZMod N) :
    ZMod.stdAddChar (-k) =
      ZMod.stdAddChar ((((ZMod.finEquiv N).symm (-k) : Fin N) : ZMod N)) := by
  -- Proof comment: the canonical `Fin N` representative of `-k` maps back to the same `ZMod N`
  -- class, so `stdAddChar` takes the same value on both sides.
  exact (congrArg ZMod.stdAddChar (zmodFinEquivSymmNatCast_eq N (-k))).symm

/-- The Fourier multiplier in the `ZMod` row recursion is the same
mode written earlier as `fourierEigenvalue`. -/
private theorem dftMode_eq_fourierEigenvalue
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (k : ZMod N) :
    ((1 - (r : ℝ)) : ℂ) + ((r : ℝ) : ℂ) * ZMod.stdAddChar (-k) =
      fourierEigenvalue N r ((ZMod.finEquiv N).symm (-k)) := by
  -- Proof comment: after transporting the character to the canonical `Fin N` representative of
  -- `-k`, the eigenvalue definition is the same scalar.
  rw [stdAddChar_finEquivNeg, fourierEigenvalue, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  ring_nf

/-- Every Fourier mode of the reindexed row evolves by multiplying by
the corresponding cyclic lazy-walk eigenvalue. -/
private theorem row_dft_closedForm
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x : Fin N) :
    ∀ n : ℕ, ∀ k : ZMod N,
      𝓕 (row N r x n) k =
        ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) *
          ((((1 - (r : ℝ)) : ℂ) + ((r : ℝ) : ℂ) * ZMod.stdAddChar (-k)) ^ n) := by
  intro n
  induction n with
  | zero =>
      intro k
      -- Proof comment: at time `0`, the row is the Dirac mass at the starting point, so its DFT
      -- is the standard character evaluated at that point.
      rw [ZMod.dft_apply]
      simp [row_zero, mul_comm]
  | succ n ih =>
      intro k
      let Φ : ZMod N → ℂ := row N r x n
      let a : ℂ := ((1 - (r : ℝ)) : ℂ)
      let b : ℂ := ((r : ℝ) : ℂ)
      let eig : ℂ := a + b * ZMod.stdAddChar (-k)
      have hrec :
          row N r x (n + 1) =
            fun z ↦ a * Φ z + b * Φ (z - 1) := by
        funext z
        exact row_reindexed_succ N r x n z
      have hsplit :
          (fun z ↦ a * Φ z + b * Φ (z - 1)) =
            (fun z ↦ a * Φ z) + fun z ↦ b * Φ (z - 1) := by
        funext z
        simp
      -- Proof comment: linearity of the DFT and the translation lemma turn the recursion into a
      -- scalar recurrence on each Fourier mode.
      rw [hrec, hsplit, LinearEquiv.map_add, ZMod.dft_const_mul, ZMod.dft_const_mul]
      simp only [Pi.add_apply]
      rw [dft_subOne]
      dsimp only [Φ]
      rw [ih]
      calc
        a * (ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) * eig ^ n) +
            b * (ZMod.stdAddChar (-k) *
              (ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) * eig ^ n))
          = ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) * (a * eig ^ n) +
              ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) *
                ((b * ZMod.stdAddChar (-k)) * eig ^ n) := by
              ac_rfl
        _ = ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) *
              ((a * eig ^ n) + ((b * ZMod.stdAddChar (-k)) * eig ^ n)) := by
              rw [← mul_add]
        _ = ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) *
              ((a + b * ZMod.stdAddChar (-k)) * eig ^ n) := by
              rw [← add_mul]
        _ = ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) * eig ^ (n + 1) := by
              simp [eig, pow_succ, mul_assoc, mul_comm]

/-- The Fourier summand that appears in the inverse-DFT expansion of
the cyclic lazy walk singleton mass. -/
private def fourierTerm
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    ZMod N → ℂ :=
  fun k ↦
    ZMod.stdAddChar (((ZMod.finEquiv N) j) * k) *
      (ZMod.stdAddChar (-((ZMod.finEquiv N) x * k)) *
        ((((1 - (r : ℝ)) : ℂ) + ((r : ℝ) : ℂ) * ZMod.stdAddChar (-k)) ^ n))

/-- Inverse discrete Fourier transform reconstructs the singleton mass
from the row Fourier coefficients using the normalized Fourier summand. -/
private theorem singletonMass_fourierExpansion
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    ((((kernel N r ^ n) x).real {j} : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ k : ZMod N, fourierTerm N r x j n k := by
  let zj : ZMod N := (ZMod.finEquiv N) j
  have hinv :
      (𝓕⁻ (𝓕 (row N r x n))) zj = row N r x n zj := by
    simpa [zj] using
      congrArg (fun Φ : ZMod N → ℂ => Φ zj)
        (LinearEquiv.symm_apply_apply (ZMod.dft (N := N) (E := ℂ)) (row N r x n))
  -- Proof comment: evaluate the inverse-DFT identity at the reindexed target state and substitute
  -- the closed form of each Fourier mode.
  simpa [row, zj, ZMod.invDFT_apply, row_dft_closedForm, smul_eq_mul,
    fourierTerm, mul_assoc, mul_left_comm, mul_comm] using hinv.symm

/-- The zero Fourier mode of the singleton-mass summand contributes
exactly `1`. -/
private theorem fourierTerm_zero
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    fourierTerm N r x j n (0 : ZMod N) = 1 := by
  -- Proof comment: at Fourier mode `0`, both characters are trivial and the eigenvalue factor is
  -- exactly `1 ^ n`.
  simp [fourierTerm]

/-- The nonzero-mode remainder is the erased Fourier sum that
measures the singleton-mass deviation from the uniform law. -/
private def fourierRemainder
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) : ℂ :=
  Finset.sum (Finset.univ.erase (0 : ZMod N)) (fourierTerm N r x j n)

/-- The phase characters in a Fourier summand have unit norm, so the
summand norm equals the norm of the eigenvalue power alone. -/
private theorem fourierTerm_norm_eq_modeNorm
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) (k : ZMod N) :
    ‖fourierTerm N r x j n k‖ =
      ‖((((1 - (r : ℝ)) : ℂ) + ((r : ℝ) : ℂ) * ZMod.stdAddChar (-k)) ^ n)‖ := by
  -- Proof comment: both character factors have norm `1`, so only the eigenvalue factor remains
  -- after taking norms.
  simp [fourierTerm, norm_mul, AddChar.norm_apply]

/-- Every nonzero Fourier summand is bounded by the spectral rate
power because the character factors have unit norm. -/
private theorem fourierTerm_norm_le_ratePow
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ)
    {k : ZMod N} (hk : k ≠ 0) :
    ‖fourierTerm N r x j n k‖ ≤ (exponentialRate N r) ^ n := by
  have hkfin : (((ZMod.finEquiv N).symm (-k) : Fin N) : ℕ) ≠ 0 := by
    intro hk0
    have hfin : ((ZMod.finEquiv N).symm (-k) : Fin N) = 0 := by
      apply Fin.ext
      simpa using hk0
    have hz : (-k : ZMod N) = 0 := by
      simpa using congrArg (ZMod.finEquiv N) hfin
    exact hk (by simpa using hz)
  -- Proof comment: rewrite the mode factor as the explicit eigenvalue, then bound its norm power
  -- by the already established spectral estimate for nonzero modes.
  rw [fourierTerm_norm_eq_modeNorm, dftMode_eq_fourierEigenvalue,
    norm_pow]
  exact pow_le_pow_left₀
    (norm_nonneg _)
    (fourierEigenvalue_norm_le_rate N hN r hkfin) n

/-- Subtracting the uniform singleton mass isolates the nonzero
Fourier modes in the inverse-DFT expansion. -/
private theorem singletonMass_remainderEq
    (N : ℕ) [NeZero N] (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    ((((kernel N r ^ n) x).real {j} : ℝ) : ℂ) - ((N : ℝ)⁻¹ : ℂ) =
      (N : ℂ)⁻¹ * fourierRemainder N r x j n := by
  exact ZMod.sub_inv_card_eq_inv_mul_sum_erase N _ (fourierTerm N r x j n)
    (singletonMass_fourierExpansion N r x j n) (fourierTerm_zero N r x j n)

/-- The nonzero Fourier remainder is bounded by the number of
nontrivial modes times the spectral rate. -/
private theorem fourierRemainder_norm_le
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) (x j : Fin N) (n : ℕ) :
    ‖fourierRemainder N r x j n‖ ≤
      (N - 1 : ℝ) * (exponentialRate N r) ^ n := by
  exact ZMod.norm_sum_erase_zero_le N _ (fourierTerm N r x j n)
    (fun {_} hk ↦ fourierTerm_norm_le_ratePow N hN r x j n hk)

/-- The `n`-step singleton mass from a fixed start differs from the
uniform mass by at most `((N - 1) / N) * rate^n`. -/
theorem singletonMass_uniformBound
    (N : ℕ) (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1) :
    ∀ x j : Fin N, ∀ n : ℕ,
      |(((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹)|
        ≤ ((N - 1 : ℝ) / N) * (exponentialRate N r) ^ n := by
  let _ : NeZero N := ⟨Nat.ne_of_gt (pos_of_two_le hN)⟩
  intro x j n
  calc
    |(((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹)|
      = ‖((((kernel N r ^ n) x).real {j} : ℝ) : ℂ) - ((N : ℝ)⁻¹ : ℂ)‖ := by
          have hcast :
              ((((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹ : ℝ) : ℂ) =
                ((((kernel N r ^ n) x).real {j} : ℝ) : ℂ) - ((N : ℝ)⁻¹ : ℂ) := by
            simp
          calc
            |(((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹)| =
                ‖((((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹ : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
            _ = ‖((((kernel N r ^ n) x).real {j} : ℝ) : ℂ) - ((N : ℝ)⁻¹ : ℂ)‖ := by
              rw [hcast]
    _ ≤ ((N - 1 : ℝ) / N) * (exponentialRate N r) ^ n :=
      ZMod.norm_sub_inv_card_le_of_eq_inv_mul N _ (fourierRemainder N r x j n) _
        (singletonMass_remainderEq N r x j n) (fourierRemainder_norm_le N hN r x j n)

/-- A uniform singleton-mass bound for all Dirac starts passes to the
law evolved from an arbitrary initial distribution. -/
private theorem compMeasure_singleton_uniformBound
    (N : ℕ) (r : Set.Ioo (0 : ℝ) 1) (μ : ProbabilityMeasure (Fin N))
    (A : ℕ → ℝ)
    (hpoint :
      ∀ x j : Fin N, ∀ n : ℕ,
        |(((kernel N r ^ n) x).real {j} - (N : ℝ)⁻¹)| ≤ A n) :
    ∀ j : Fin N, ∀ n : ℕ,
      |((((kernel N r ^ n) ∘ₘ (μ : Measure (Fin N))).real {j}) - (N : ℝ)⁻¹)|
        ≤ A n := by
  have hNpos : 0 < N := by
    obtain ⟨i, -⟩ :
        (Set.univ : Set (Fin N)).Nonempty :=
      MeasureTheory.nonempty_of_measure_ne_zero (μ := (μ : Measure (Fin N))) (by simp)
    exact fin_pos i
  intro j n
  -- Proof comment: rewrite the target singleton mass as the uniform invariant singleton mass
  -- before applying the generic finite-state averaging lemma.
  simpa [uniformDistribution_realSingleton_eq_inv N hNpos j] using
    (MeasureTheory.Measure.comp_singletonGap_le_of_rowBound
      (κ := kernel N r ^ n)
      (μ := μ)
      (π := uniformDistribution N hNpos)
      (A := A n)
      (hpoint := fun x y ↦ by
        rw [uniformDistribution_realSingleton_eq_inv N hNpos y]
        exact hpoint x y n)
      j)

/-- On the finite state space `Fin N`, a uniform singleton-mass
estimate yields a total-variation estimate by testing against bounded measurable functions. -/
private theorem totalVariation_le_of_singletonUniformBound
    (N : ℕ) (ρ π : ProbabilityMeasure (Fin N)) (A : ℝ)
    (hsingleton :
      ∀ j : Fin N,
        |((ρ : Measure (Fin N)).real {j} - (π : Measure (Fin N)).real {j})| ≤ A) :
    totalVariationDistance ρ π ≤ (N : ℝ) * A / 2 := by
  -- Proof comment: invoke the generic finite-state total-variation bridge specialized to `Fin N`.
  simpa [Fintype.card_fin] using
    (ProbabilityTheory.totalVariationDistance_le_of_singletonGap
      (ρ := ρ) (π := π) (A := A) hsingleton)

/-- For `2 ≤ N`, the total variation distance from the uniform law after `n` steps
of the cyclic lazy walk is bounded by `C * (exponentialRate N r)^n` for a nonnegative
constant `C` and every time `n`, starting from any initial probability law. -/
theorem exponentialConvergence
    (N : ℕ) (hN : 2 ≤ N) (r : Set.Ioo (0 : ℝ) 1)
    (μ : ProbabilityMeasure (Fin N)) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ n : ℕ,
          let κn : Kernel (Fin N) (Fin N) := kernel N r ^ n
          totalVariationDistance
            (⟨κn ∘ₘ (μ : Measure (Fin N)), inferInstance⟩ :
              ProbabilityMeasure (Fin N))
            (uniformDistribution N (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN))
            ≤ C * (exponentialRate N r) ^ n := by
  have hNpos : 0 < N := pos_of_two_le hN
  refine ⟨(N - 1 : ℝ) / 2, by
    have hNreal_one_le : (1 : ℝ) ≤ N := by
      exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt hNpos)
    nlinarith, ?_⟩
  intro n
  let κn : Kernel (Fin N) (Fin N) := kernel N r ^ n
  let A : ℝ := ((N - 1 : ℝ) / N) * (exponentialRate N r) ^ n
  have hA_nonneg : 0 ≤ A := by
    -- Proof comment: both the prefactor `((N - 1) / N)` and the spectral rate power are
    -- nonnegative.
    refine mul_nonneg ?_ (exponentialRate_pow_nonneg N r n)
    have hNreal_pos : 0 < (N : ℝ) := by exact_mod_cast hNpos
    have hNreal_one_le : (1 : ℝ) ≤ N := by
      exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt hNpos)
    exact div_nonneg (sub_nonneg.mpr hNreal_one_le) hNreal_pos.le
  have hsingletons :
      ∀ j : Fin N,
        |((κn ∘ₘ (μ : Measure (Fin N))).real {j} -
            (uniformDistribution N hNpos : Measure (Fin N)).real {j})| ≤ A := by
    intro j
    have havg :=
      compMeasure_singleton_uniformBound N r μ
        (A := fun m : ℕ ↦
          ((N - 1 : ℝ) / N) * (exponentialRate N r) ^ m)
        (hpoint := singletonMass_uniformBound N hN r)
        j n
    simpa [κn, A, uniformDistribution_realSingleton_eq_inv N hNpos j] using havg
  have htv :
      totalVariationDistance
          (⟨κn ∘ₘ (μ : Measure (Fin N)), inferInstance⟩ : ProbabilityMeasure (Fin N))
          (uniformDistribution N hNpos)
        ≤ (N : ℝ) * A / 2 :=
    totalVariation_le_of_singletonUniformBound
      N
      (ρ := ⟨κn ∘ₘ (μ : Measure (Fin N)), inferInstance⟩)
      (π := uniformDistribution N hNpos)
      A hsingletons
  have hNreal_ne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hNpos
  -- Proof comment: substitute the explicit singleton constant `A` to recover the textbook
  -- convergence factor with prefactor `((N - 1) / 2)`.
  calc
    totalVariationDistance
        (⟨κn ∘ₘ (μ : Measure (Fin N)), inferInstance⟩ : ProbabilityMeasure (Fin N))
        (uniformDistribution N hNpos)
      ≤ (N : ℝ) * A / 2 := htv
    _ = ((N - 1 : ℝ) / 2) * (exponentialRate N r) ^ n := by
          dsimp [A]
          field_simp [hNreal_ne]

end ProbabilityTheory.CyclicLazyWalk
