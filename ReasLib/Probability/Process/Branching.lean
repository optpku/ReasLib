/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
import ReasLib.Probability.Convolution.Nat
import ReasLib.Probability.RandomSum
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Branching processes and offspring transition laws

The population in each generation is the sum of the offspring counts for
the parents in the previous generation. When the offspring counts are
independent with common law `q`, the sum for `x` parents has the `x`-fold
convolution of `q`. These convolution laws define a stochastic transition
matrix and its associated kernel, with zero population absorbing.

The module proves measurability of the populations with respect to the
offspring history and almost-everywhere invariance under changes to the
offspring array on a null set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal MeasureTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The branching process started from `x` with offspring array `Y`, where `Y n i`
counts the offspring of parent `i` in generation `n`. -/
@[expose] def branchingProcess (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ ↦ x
  | n + 1 => fun ω ↦ Finset.sum (Finset.range (branchingProcess x Y n ω)) (fun i ↦ Y n i ω)

section
omit [MeasurableSpace Ω]

/-- The branching process starts from the deterministic population `x`. -/
theorem branchingProcess_zero (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) :
    branchingProcess x Y 0 = fun _ ↦ x := rfl

/-- The next population is the sum of the current population's offspring counts. -/
theorem branchingProcess_succ (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) (n : ℕ) :
    branchingProcess x Y (n + 1) =
      fun ω ↦ Finset.sum (Finset.range (branchingProcess x Y n ω)) (fun i ↦ Y n i ω) := rfl

end

/-- If each offspring coordinate is measurable, then every generation
size in the branching process is measurable. -/
theorem measurable_branchingProcess
    (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) (hY_meas : ∀ n i, Measurable (Y n i)) :
    ∀ n, Measurable (branchingProcess x Y n) := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the initial population is the constant map `x`.
      simp [branchingProcess_zero]
  | succ n ih =>
      -- Proof comment: the successor generation is a measurable random sum of measurable
      -- offspring counts over the measurable parent-count variable.
      rw [branchingProcess_succ, ← funext (natRandomSum_apply (branchingProcess x Y n) (Y n))]
      exact measurable_natRandomSum (branchingProcess x Y n) ih (Y n) (hY_meas n)

/-- Coordinatewise almost-everywhere equality of offspring arrays
propagates to almost-everywhere equality of every branching generation. -/
theorem branchingProcess_congr_ae
    (μ : Measure Ω) (x : ℕ) {Y Z : ℕ → ℕ → Ω → ℕ}
    (hYZ : ∀ n i, Y n i =ᵐ[μ] Z n i) :
    ∀ n, branchingProcess x Y n =ᵐ[μ] branchingProcess x Z n := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: both branching processes start from the same deterministic population.
      simp [branchingProcess_zero]
  | succ n ih =>
      have hrow : ∀ᵐ ω ∂μ, ∀ i, Y n i ω = Z n i ω := by
        rw [ae_all_iff]
        intro i
        exact hYZ n i
      -- Proof comment: once the previous generation sizes and the whole current offspring row
      -- agree, the successor-generation sums agree pointwise.
      filter_upwards [ih, hrow] with ω hprev hrowω
      simp [branchingProcess, hprev, hrowω]

/-- The `x`-fold offspring law obtained by convolving the one-particle offspring distribution `q`
`x` times. The zero-fold law is the point mass at zero. -/
@[expose] def branchingOffspringPMF (q : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | n + 1 =>
      (branchingOffspringPMF q n).bind fun k ↦
        q.map (fun l : ℕ ↦ k + l)

-- Proof sketch: unfold the recursive definition of `branchingOffspringPMF` at `0`.
/-- The zeroth offspring convolution is the Dirac mass at `0`. -/
theorem branchingOffspringPMF_zero (q : PMF ℕ) :
    branchingOffspringPMF q 0 = PMF.pure 0 := by
  -- Unfold the recursive definition at the initial generation.
  rfl

-- Proof sketch: unfold the recursive definition at `n + 1`; the next convolution adds one more
-- offspring variable with law `q`.
/-- The successor step of the offspring-convolution recursion. -/
theorem branchingOffspringPMF_succ (q : PMF ℕ) (n : ℕ) :
    branchingOffspringPMF q (n + 1) =
      (branchingOffspringPMF q n).bind fun k ↦
        q.map (fun l : ℕ ↦ k + l) := by
  -- Unfold the recursive definition at the successor generation.
  rfl

/-- The transition matrix for offspring law `q` assigns entry `(x, y)` the mass at `y`
of the `x`-fold offspring convolution. -/
@[expose] def branchingTransitionMatrix (q : PMF ℕ) : ℕ → ℕ → ℝ≥0∞ :=
  fun x y ↦ branchingOffspringPMF q x y

-- Each row is an offspring PMF, so its total mass is `1`.
/-- The branching-process transition matrix is stochastic. -/
theorem branchingTransitionMatrix_isStochasticMatrix (q : PMF ℕ) :
    IsStochasticMatrix (branchingTransitionMatrix q) := by
  intro x
  -- Each row is exactly the PMF `branchingOffspringPMF q x`, so its total mass is `1`.
  simp [branchingTransitionMatrix]

/-- The one-step transition kernel of the branching process associated with the offspring law `q`,
given by the discrete kernel of the branching transition matrix. -/
@[expose] def branchingTransitionKernel (q : PMF ℕ) : Kernel ℕ ℕ :=
  discreteMatrixKernel (branchingTransitionMatrix q)

/-- Evaluating the branching transition matrix at `(x,y)` gives the `y`-mass of the `x`-fold
offspring convolution. -/
theorem branchingTransitionMatrix_apply (q : PMF ℕ) (x y : ℕ) :
    branchingTransitionMatrix q x y = branchingOffspringPMF q x y := rfl

-- Proof sketch: unfold `branchingTransitionKernel`; `discreteMatrixKernel` stores exactly the row
-- measures determined by the point masses `branchingOffspringPMF q x y`, which is the PMF measure
-- `(branchingOffspringPMF q x).toMeasure`.
/-- Evaluating the branching transition kernel at `x` gives the measure associated with the
`x`-fold offspring PMF. -/
theorem branchingTransitionKernel_apply (q : PMF ℕ) (x : ℕ) :
    branchingTransitionKernel q x = (branchingOffspringPMF q x).toMeasure := by
  -- Compare the two measures on an arbitrary measurable set in the discrete state space `ℕ`.
  ext s hs
  rw [branchingTransitionKernel, discreteMatrixKernel_apply, Measure.sum_apply _ hs,
    PMF.toMeasure_apply _ hs]
  -- The row of the discrete kernel is the indicator expansion of the PMF measure.
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · simp [Measure.smul_apply, smul_eq_mul, branchingTransitionMatrix_apply, hy]
  · simp [Measure.smul_apply, smul_eq_mul, branchingTransitionMatrix_apply, hy]

/-- The singleton mass of the branching transition kernel is the corresponding matrix entry. -/
theorem branchingTransitionKernel_apply_singleton (q : PMF ℕ) (x y : ℕ) :
    branchingTransitionKernel q x {y} = branchingTransitionMatrix q x y :=
  discreteMatrixKernel_singleton (branchingTransitionMatrix q) x y

/-- The branching transition kernel is Markov because its rows are the
PMF measures `branchingOffspringPMF q x`. -/
instance branchingTransitionKernel_isMarkov (q : PMF ℕ) :
    IsMarkovKernel (branchingTransitionKernel q) :=
  discreteMatrixKernel_isMarkovKernel (branchingTransitionMatrix q)
    (branchingTransitionMatrix_isStochasticMatrix q)

/-- Convolving the `n`-fold offspring law with one more copy of `q`
matches the recursive PMF successor. -/
theorem branchingOffspringPMF_toMeasure_succ (q : PMF ℕ) (n : ℕ) :
    (branchingOffspringPMF q n).toMeasure ∗ q.toMeasure =
      (branchingOffspringPMF q (n + 1)).toMeasure := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  -- Proof comment: on the discrete state space `ℕ`, it is enough to compare singleton masses.
  rw [Measure.conv_apply_singleton_nat]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (branchingOffspringPMF q n).toMeasure ({a} : Set ℕ) * q.toMeasure ({b} : Set ℕ)) k]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [branchingOffspringPMF_succ, PMF.bind_apply]
  have htsum :
      (∑' a, (branchingOffspringPMF q n) a * (q.map (fun l : ℕ ↦ a + l)) k) =
        ∑ a ∈ Finset.range (k + 1), (branchingOffspringPMF q n) a * (q.map (fun l : ℕ ↦ a + l)) k := by
    exact tsum_eq_sum fun a ha ↦ by
      have hka : k < a := by
        have hnot : ¬ a < k + 1 := by
          simpa using ha
        omega
      have hzero : (q.map (fun l : ℕ ↦ a + l)) k = 0 := by
        rw [← PMF.toMeasure_apply_singleton
          (q.map (fun l : ℕ ↦ a + l)) k (measurableSet_singleton k)]
        rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton k)]
        have hpre : (fun l : ℕ ↦ a + l) ⁻¹' ({k} : Set ℕ) = ∅ := by
          ext l
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          exact (Nat.not_le_of_gt hka) <| h ▸ Nat.le_add_right a l
        simp [hpre]
      simp [hzero]
  rw [htsum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hak : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  congr 1
  rw [← PMF.toMeasure_apply_singleton
    (q.map (fun l : ℕ ↦ a + l)) k (measurableSet_singleton k)]
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton k)]
  have hpre : (fun l : ℕ ↦ a + l) ⁻¹' ({k} : Set ℕ) = {k - a} := by
    ext l
    simp
    omega
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (k - a))]

/-- The mass at zero of the `m`-fold offspring convolution is the `m`th power of
the probability of zero offspring. -/
theorem branchingOffspringPMF_apply_zero (q : PMF ℕ) (m : ℕ) :
    branchingOffspringPMF q m 0 = (q 0) ^ m := by
  induction m with
  | zero =>
      -- Proof comment: the zeroth offspring convolution is the Dirac mass at `0`.
      simp [branchingOffspringPMF_zero]
  | succ m ih =>
      -- Proof comment: to end at total offspring `0`, both the previous partial total and the new
      -- offspring count must already be `0`.
      rw [branchingOffspringPMF_succ, PMF.bind_apply, tsum_eq_single 0]
      · rw [← PMF.toMeasure_apply_singleton
          (q.map (fun l : ℕ ↦ 0 + l)) 0 (measurableSet_singleton 0)]
        rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton 0)]
        have hpre :
            (fun l : ℕ ↦ 0 + l) ⁻¹' ({0} : Set ℕ) = {0} := by
          ext l
          simp
        rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
        calc
          branchingOffspringPMF q m 0 * q 0 = (q 0) ^ m * q 0 := by rw [ih]
          _ = (q 0) ^ (m + 1) := by rw [pow_succ', mul_comm]
      · intro k hk
        have hmap_zero : q.map (fun l : ℕ ↦ k + l) 0 = 0 := by
          rw [← PMF.toMeasure_apply_singleton
            (q.map (fun l : ℕ ↦ k + l)) 0 (measurableSet_singleton 0)]
          rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton 0)]
          have hpre :
              (fun l : ℕ ↦ k + l) ⁻¹' ({0} : Set ℕ) = ∅ := by
            ext l
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
            constructor
            · intro h
              omega
            · intro h
              exact False.elim h
          simp [hpre]
        simp [hmap_zero]

/-- The finite offspring-row sum has the recursive convolution law
`branchingOffspringPMF q m`. -/
theorem offspringRowSum_hasLaw
    (P : ProbabilityMeasure Ω) (q : PMF ℕ) (Y : ℕ → ℕ → Ω → ℕ)
    (hY_indep : iIndepFun (fun ni : ℕ × ℕ ↦ Y ni.1 ni.2) (P : Measure Ω))
    (hY_law : ∀ n i, HasLaw (Y n i) q.toMeasure (P : Measure Ω))
    (n m : ℕ) :
    HasLaw (fun ω ↦ Finset.sum (Finset.range m) (fun i ↦ Y n i ω))
      (branchingOffspringPMF q m).toMeasure (P : Measure Ω) := by
  induction m with
  | zero =>
      -- Proof comment: the empty offspring sum is the constant zero random variable.
      refine HasLaw.mk aemeasurable_const ?_
      ext s hs
      simp [branchingOffspringPMF_zero, PMF.toMeasure_pure]
  | succ m ih =>
      let rowSum : Ω → ℕ := fun ω ↦ Finset.sum (Finset.range m) (fun j ↦ Y n j ω)
      have hrowSum_eq : (∑ j ∈ Finset.range m, Y n j) = rowSum := by
        funext ω
        simp [rowSum]
      let g : ℕ → ℕ × ℕ := fun i ↦ (n, i)
      have hrow_indep' :
          iIndepFun ((fun ni : ℕ × ℕ ↦ Y ni.1 ni.2) ∘ g) (P : Measure Ω) :=
        hY_indep.precomp <| by
          intro i j hij
          simpa [g] using congrArg Prod.snd hij
      have hrow_indep : iIndepFun (fun i : ℕ ↦ Y n i) (P : Measure Ω) := by
        simpa only [g, Function.comp_def] using hrow_indep'
      have hsum_indep_base :
          IndepFun (∑ j ∈ Finset.range m, Y n j) (Y n m) (P : Measure Ω) := by
        exact
          (hrow_indep.indepFun_sum_range_succ₀
            (fun i ↦ (hY_law n i).aemeasurable) m)
      have hsum_indep :
          IndepFun rowSum (Y n m) (P : Measure Ω) :=
        hsum_indep_base.congr (Filter.EventuallyEq.of_eq hrowSum_eq) Filter.EventuallyEq.rfl
      have ihRow :
          HasLaw rowSum (branchingOffspringPMF q m).toMeasure (P : Measure Ω) := by
        simpa [rowSum] using ih
      have hstep :
          HasLaw (fun ω ↦ rowSum ω + Y n m ω)
            (((branchingOffspringPMF q m).toMeasure) ∗ q.toMeasure) (P : Measure Ω) :=
        hsum_indep.hasLaw_add ihRow (hY_law n m)
      -- Proof comment: append one more independent offspring variable and normalize the
      -- resulting convolution with the recursive PMF law.
      simpa [rowSum, Finset.sum_range_succ, branchingOffspringPMF_toMeasure_succ] using hstep

/-- The sigma-algebra generated by offspring rows strictly before
generation `n`. -/
abbrev offspringPast
    (Y : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ ij ∈ {ij : ℕ × ℕ | ij.1 < n},
    MeasurableSpace.comap (fun ω ↦ Y ij.1 ij.2 ω) inferInstance

section
omit [MeasurableSpace Ω]

/-- Enlarging the cutoff generation enlarges the past-offspring
sigma-algebra. -/
theorem offspringPast_mono {Y : ℕ → ℕ → Ω → ℕ} :
    Monotone (offspringPast Y) := by
  intro n k hnk
  refine iSup_le ?_
  intro ij
  refine iSup_le ?_
  intro hij
  exact le_iSup_of_le ij <| le_iSup_of_le (lt_of_lt_of_le hij hnk) le_rfl

end

section
omit [MeasurableSpace Ω]

/-- Every generation size is measurable with respect to the offspring
rows revealed up to that generation. -/
theorem branchingProcess_measurable_offspringPast_self
    (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) :
    ∀ n, Measurable[offspringPast Y n] (branchingProcess x Y n) := by
  intro n
  have hPastMono : Monotone (offspringPast Y) := offspringPast_mono
  induction n with
  | zero =>
      -- Proof comment: the initial population is the deterministic constant `x`.
      simp [branchingProcess_zero]
  | succ n ih =>
      have hT :
          Measurable[offspringPast Y (n + 1)] (branchingProcess x Y n) :=
        Measurable.mono ih
          (hPastMono (show n ≤ n + 1 by omega)) le_rfl
      have hX :
          ∀ i, Measurable[offspringPast Y (n + 1)] (Y n i) := by
        intro i
        refine measurable_iff_comap_le.mpr ?_
        exact le_iSup_of_le (n, i) <| le_iSup_of_le (by simp) le_rfl
      -- Proof comment: the next generation is a measurable random sum over the fresh row.
      rw [branchingProcess_succ, ← funext
        (@natRandomSum_apply Ω (offspringPast Y (n + 1)) (branchingProcess x Y n) (Y n))]
      exact @measurable_natRandomSum Ω (offspringPast Y (n + 1))
        (branchingProcess x Y n) hT (Y n) hX

end

section
omit [MeasurableSpace Ω]

/-- Any earlier generation is measurable with respect to any later
past-offspring sigma-algebra. -/
theorem branchingProcess_measurable_offspringPast
    (x : ℕ) (Y : ℕ → ℕ → Ω → ℕ) :
    ∀ {k n}, k ≤ n → Measurable[offspringPast Y n] (branchingProcess x Y k) := by
  intro k n hkn
  have hPastMono : Monotone (offspringPast Y) := offspringPast_mono
  -- Proof comment: monotonicity of `offspringPast` lets us weaken the relative measurability
  -- statement from generation `k` to any later cutoff `n`.
  exact Measurable.mono
    (branchingProcess_measurable_offspringPast_self x Y k) (hPastMono hkn) le_rfl

end

end ProbabilityTheory
