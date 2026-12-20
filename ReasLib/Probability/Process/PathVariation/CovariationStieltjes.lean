/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation.Covariation
public import ReasLib.MeasureTheory.Integral.SignedMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Stieltjes integration against quadratic covariation

For two continuous real paths with continuous dyadic self- and mixed
covariations, suppose a signed measure represents the mixed bracket by its
masses on closed initial intervals. Then the dyadic sums of increment
products weighted by a continuous function converge to the signed
Lebesgue–Stieltjes integral of that weight. The proof uses polarization
to reduce to weighted sums against the quadratic variations of the
sum and difference paths.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25
  (the covariation term in the multidimensional Itô formula).
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

open TimePartition (dyadicPartitionSequence)

/-- Integrating the constant weight `1` against a signed Stieltjes
measure on `[0,T]` recovers the signed mass of that interval. -/
private theorem signedLebesgueStieltjesIntegralUpTo_one_eq_apply
    (μ : SignedMeasure ℝ) (T : NNReal) :
    signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) μ T =
      μ (Set.Icc (0 : ℝ) T) := by
  -- Proof comment: expand the Jordan decomposition formula and evaluate the constant integrals as
  -- the real masses of the positive and negative Jordan parts on the same interval.
  rw [signedLebesgueStieltjesIntegralUpTo_eq]
  have happly :
      μ.toJordanDecomposition.toSignedMeasure (Set.Icc (0 : ℝ) T) =
        μ (Set.Icc (0 : ℝ) T) :=
    congrArg (fun s : SignedMeasure ℝ => s (Set.Icc (0 : ℝ) T))
      (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
  simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply, measureReal_def,
    measurableSet_Icc] using happly

/-- Mapping a measure on `NNReal` to `ℝ` along the coercion preserves the
real mass of the interval `[0,T]`. -/
private theorem mapNNRealMeasure_real_Icc_eq
    (μ : Measure NNReal) (T : NNReal) :
    (Measure.map ((↑) : NNReal → ℝ) μ).real (Set.Icc (0 : ℝ) T) =
      μ.real (Set.Icc 0 T) := by
  -- Proof comment: compute the mapped mass using the measurable embedding `NNReal → ℝ`.
  have hpre :
      ((↑) : NNReal → ℝ) ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T := by
    ext x
    simp
  rw [measureReal_def, measureReal_def,
    Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Icc]
  simp [hpre]

/-- Integrating the prefix indicator `1_[0,τ]` over `[0,T]` against a
measure recovers the interval mass `μ (Set.Icc 0 τ)` whenever `τ ≤ T`. -/
private theorem setIntegral_indicatorIcc_eq_intervalMass
    (μ : Measure ℝ) {τ T : ℝ} (hτT : τ ≤ T) :
    ∫ s in Set.Icc (0 : ℝ) T,
        Set.indicator (Set.Icc (0 : ℝ) τ) (fun _ ↦ (1 : ℝ)) s ∂μ =
      μ.real (Set.Icc (0 : ℝ) τ) := by
  have hinter :
      Set.Icc (0 : ℝ) T ∩ Set.Icc (0 : ℝ) τ = Set.Icc (0 : ℝ) τ := by
    ext s
    constructor
    · intro hs
      exact hs.2
    · intro hs
      exact ⟨⟨hs.1, le_trans hs.2 hτT⟩, hs⟩
  have hinter' :
      Set.Icc (0 : ℝ) τ ∩ Set.Icc (0 : ℝ) T = Set.Icc (0 : ℝ) τ := by
    rw [Set.inter_comm, hinter]
  -- Proof comment: collapse the outer interval restriction with the inner prefix indicator.
  calc
    ∫ s in Set.Icc (0 : ℝ) T,
        Set.indicator (Set.Icc (0 : ℝ) τ) (fun _ ↦ (1 : ℝ)) s ∂μ
        = ∫ s, Set.indicator (Set.Icc (0 : ℝ) τ) (fun _ ↦ (1 : ℝ)) s
            ∂(μ.restrict (Set.Icc (0 : ℝ) T)) := by
          rfl
    _ = ∫ s in Set.Icc (0 : ℝ) τ, (1 : ℝ) ∂(μ.restrict (Set.Icc (0 : ℝ) T)) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ s in Set.Icc (0 : ℝ) τ, (1 : ℝ) ∂μ := by
          simp [Measure.restrict_restrict, hinter']
    _ = μ.real (Set.Icc (0 : ℝ) τ) := by
          rw [integral_const, measureReal_restrict_apply_univ]
          simp [smul_eq_mul]

/-- Integrating the prefix indicator `1_[0,τ]` against a signed
Stieltjes measure on `[0,T]` recovers the anchored interval mass `μ (Set.Icc 0 τ)` whenever
`τ ≤ T`. -/
private theorem signedLebesgueStieltjesIntegralUpTo_indicatorIcc_eq_apply
    (μ : SignedMeasure ℝ) {τ T : NNReal} (hτT : τ ≤ T) :
    signedLebesgueStieltjesIntegralUpTo
        (Set.indicator (Set.Icc (0 : ℝ) (τ : ℝ)) (fun _ ↦ (1 : ℝ)))
        μ
        T =
      μ (Set.Icc (0 : ℝ) τ) := by
  rw [signedLebesgueStieltjesIntegralUpTo_eq,
    setIntegral_indicatorIcc_eq_intervalMass (μ := μ.toJordanDecomposition.posPart)
      (τ := (τ : ℝ)) (T := (T : ℝ)) (show (τ : ℝ) ≤ T by exact_mod_cast hτT),
    setIntegral_indicatorIcc_eq_intervalMass (μ := μ.toJordanDecomposition.negPart)
      (τ := (τ : ℝ)) (T := (T : ℝ)) (show (τ : ℝ) ≤ T by exact_mod_cast hτT)]
  -- Proof comment: the remaining difference of Jordan masses is the signed interval mass.
  have happly :
      μ.toJordanDecomposition.toSignedMeasure (Set.Icc (0 : ℝ) τ) =
        μ (Set.Icc (0 : ℝ) τ) :=
    congrArg (fun s : SignedMeasure ℝ => s (Set.Icc (0 : ℝ) τ))
      (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
  simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply, measureReal_def,
    measurableSet_Icc] using happly

/-- On the half-line, the real mass of `Set.Ioc a b` is the difference
of the anchored interval masses `μ (Set.Icc 0 b)` and `μ (Set.Icc 0 a)`. -/
private theorem measureReal_Ioc_eq_sub_Icc
    (μ : Measure ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfinite : μ (Set.Icc (0 : ℝ) b) ≠ ⊤) :
    μ.real (Set.Ioc a b) =
      μ.real (Set.Icc (0 : ℝ) b) - μ.real (Set.Icc (0 : ℝ) a) := by
  have hunion : Set.Icc (0 : ℝ) b = Set.Icc (0 : ℝ) a ∪ Set.Ioc a b := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨lt_of_not_ge hxa, hx.2⟩
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hx.1, le_trans hx.2 hab⟩
      · exact ⟨le_trans ha (le_of_lt hx.1), hx.2⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hxIcc hxIoc
    exact (not_lt_of_ge hxIcc.2) hxIoc.1
  have hIccFinite : μ (Set.Icc (0 : ℝ) a) ≠ ⊤ := by
    refine ne_of_lt <| lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfinite)
    exact measure_mono fun x hx ↦ ⟨hx.1, le_trans hx.2 hab⟩
  have hIocFinite : μ (Set.Ioc a b) ≠ ⊤ := by
    refine ne_of_lt <| lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfinite)
    exact measure_mono fun x hx ↦ ⟨le_trans ha (le_of_lt hx.1), hx.2⟩
  have hmass :
      μ.real (Set.Icc (0 : ℝ) b) =
        μ.real (Set.Icc (0 : ℝ) a) + μ.real (Set.Ioc a b) := by
    have hmassUnion :
        μ.real (Set.Icc (0 : ℝ) a ∪ Set.Ioc a b) =
          μ.real (Set.Icc (0 : ℝ) a) + μ.real (Set.Ioc a b) := by
      simpa using
        (measureReal_union₀ (μ := μ) (s := Set.Icc (0 : ℝ) a) (t := Set.Ioc a b)
          measurableSet_Ioc.nullMeasurableSet
          hdisj.aedisjoint
          hIccFinite
          hIocFinite)
    simpa [hunion] using hmassUnion
  -- Proof comment: solve the finite-additivity identity for the interval cell mass.
  linarith

/-- On the half-line, a signed interval mass on `Set.Ioc a b` is the
difference of the anchored masses on `Set.Icc 0 b` and `Set.Icc 0 a`. -/
private theorem signedMeasure_Ioc_eq_sub_Icc
    (μ : SignedMeasure ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    μ (Set.Ioc a b) =
      μ (Set.Icc (0 : ℝ) b) - μ (Set.Icc (0 : ℝ) a) := by
  have hioc :
      μ (Set.Ioc a b) =
        μ.toJordanDecomposition.posPart.real (Set.Ioc a b) -
          μ.toJordanDecomposition.negPart.real (Set.Ioc a b) := by
    have happly :
        μ.toJordanDecomposition.toSignedMeasure (Set.Ioc a b) =
          μ (Set.Ioc a b) :=
      congrArg (fun s : SignedMeasure ℝ => s (Set.Ioc a b))
        (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
    simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply,
      measureReal_def, measurableSet_Ioc] using happly.symm
  have hiccb :
      μ (Set.Icc (0 : ℝ) b) =
        μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) b) -
          μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) b) := by
    have happly :
        μ.toJordanDecomposition.toSignedMeasure (Set.Icc (0 : ℝ) b) =
          μ (Set.Icc (0 : ℝ) b) :=
      congrArg (fun s : SignedMeasure ℝ => s (Set.Icc (0 : ℝ) b))
        (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
    simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply,
      measureReal_def, measurableSet_Icc] using happly.symm
  have hicca :
      μ (Set.Icc (0 : ℝ) a) =
        μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) a) -
          μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) a) := by
    have happly :
        μ.toJordanDecomposition.toSignedMeasure (Set.Icc (0 : ℝ) a) =
          μ (Set.Icc (0 : ℝ) a) :=
      congrArg (fun s : SignedMeasure ℝ => s (Set.Icc (0 : ℝ) a))
        (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
    simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply,
      measureReal_def, measurableSet_Icc] using happly.symm
  have hpos :
      μ.toJordanDecomposition.posPart.real (Set.Ioc a b) =
        μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) b) -
          μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) a) :=
    measureReal_Ioc_eq_sub_Icc (μ := μ.toJordanDecomposition.posPart) ha hab (by simp)
  have hneg :
      μ.toJordanDecomposition.negPart.real (Set.Ioc a b) =
        μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) b) -
          μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) a) :=
    measureReal_Ioc_eq_sub_Icc (μ := μ.toJordanDecomposition.negPart) ha hab (by simp)
  calc
    μ (Set.Ioc a b)
        = μ.toJordanDecomposition.posPart.real (Set.Ioc a b) -
            μ.toJordanDecomposition.negPart.real (Set.Ioc a b) := hioc
    _ =
        (μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) b) -
            μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) a)) -
          (μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) b) -
            μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) a)) := by
      rw [hpos, hneg]
    _ =
        (μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) b) -
            μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) b)) -
          (μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) a) -
            μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) a)) := by
      ring
    _ = μ (Set.Icc (0 : ℝ) b) - μ (Set.Icc (0 : ℝ) a) := by
      rw [← hiccb, ← hicca]

/-- On a finite measure, the prefix indicator `1_[0,τ]` is integrable.
-/
private theorem integrable_indicatorIcc_one
    (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ) :
    Integrable (Set.indicator (Set.Icc (0 : ℝ) τ) (fun _ ↦ (1 : ℝ))) μ := by
  -- Proof comment: the integrand is a bounded measurable indicator on a finite measure space.
  simpa using ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)

/-- The dyadic coarse left-step staircase written as a constant plus
prefix indicators on the real interval `[0,T]`. -/
private noncomputable def dyadicPrefixStaircase
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) : ℝ → ℝ :=
  fun s ↦
    H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1)) +
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) fun i ↦
        (H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))) *
          Set.indicator (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
            (fun _ ↦ (1 : ℝ)) s

/-- The dyadic prefix staircase is a measurable real-valued function.
-/
private theorem measurable_dyadicPrefixStaircase
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) :
    Measurable (dyadicPrefixStaircase H T n) := by
  -- Proof comment: the staircase is a constant plus a finite sum of measurable indicators.
  unfold dyadicPrefixStaircase
  refine measurable_const.add ?_
  refine Finset.measurable_sum _ ?_
  intro i hi
  exact measurable_const.mul (measurable_const.indicator measurableSet_Icc)

/-- On `[0,T]`, the real-valued prefix staircase is the dyadic
`dyadicCoarseIccStep` pulled back along the coercion `NNReal → ℝ`. -/
private theorem dyadicPrefixStaircase_eq_coarseIccStepOnIcc
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    dyadicPrefixStaircase H T n s = dyadicCoarseIccStep H n T s.toNNReal := by
  have hs0 : 0 ≤ s := hs.1
  unfold dyadicPrefixStaircase dyadicCoarseIccStep
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hmem :
      s ∈ Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ) ↔
        s.toNNReal ∈ Set.Icc 0 (dyadicPartitionSequence n (i + 1)) := by
    constructor
    · intro hsIcc
      refine ⟨bot_le, ?_⟩
      have hs_le :
          (s.toNNReal : ℝ) ≤ (dyadicPartitionSequence n (i + 1) : ℝ) := by
        simpa [Real.toNNReal_of_nonneg hsIcc.1] using hsIcc.2
      exact_mod_cast hs_le
    · intro hsIcc
      refine ⟨hs0, ?_⟩
      have hs_le : (s.toNNReal : ℝ) ≤ (dyadicPartitionSequence n (i + 1) : ℝ) := by
        exact_mod_cast hsIcc.2
      simpa [Real.toNNReal_of_nonneg hs0] using hs_le
  by_cases hsIcc : s ∈ Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)
  · have hsIccNN : s.toNNReal ∈ Set.Icc 0 (dyadicPartitionSequence n (i + 1)) :=
      hmem.mp hsIcc
    simp [hsIcc, hsIccNN]
  · have hsIccNN : s.toNNReal ∉ Set.Icc 0 (dyadicPartitionSequence n (i + 1)) := by
      intro hs'
      exact hsIcc (hmem.mpr hs')
    simp [hsIcc, hsIccNN]

/-- On `[0,T]`, the dyadic prefix staircase samples `H` at the
predecessor point of the evaluation time in the `n`-th dyadic row. -/
private theorem dyadicPrefixStaircase_eq_partitionPredecessorPoint
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    dyadicPrefixStaircase H T n s =
      H (TimePartition.dyadicBoundaryPoint s.toNNReal n) := by
  have hsNN : s.toNNReal ∈ Set.Icc 0 T := by
    refine ⟨bot_le, ?_⟩
    have hs_le : (s.toNNReal : ℝ) ≤ T := by
      simpa [Real.toNNReal_of_nonneg hs.1] using hs.2
    exact_mod_cast hs_le
  -- Proof comment: transport the real staircase to the canonical `dyadicCoarseIccStep`, then reuse the
  -- predecessor-point description for that staircase.
  rw [dyadicPrefixStaircase_eq_coarseIccStepOnIcc H T n hs]
  simpa using dyadicCoarseIccStep_eq_partitionPredecessorValue H n T s.toNNReal hsNN

/-- Integrating the dyadic prefix staircase against a finite measure on
`[0,T]` expands into the corresponding anchored interval masses. -/
private theorem setIntegral_dyadicPrefixStaircase_eq_massSum
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) (μ : Measure ℝ)
    (hμfinite : μ (Set.Icc (0 : ℝ) T) ≠ ⊤) :
    ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s ∂μ =
      H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1)) *
          μ.real (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) fun i ↦
          (H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))) *
            μ.real (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
  let N := partitionBoundIndex dyadicPartitionSequence n T
  let ν : Measure ℝ := μ.restrict (Set.Icc (0 : ℝ) T)
  let cLast : ℝ := H (dyadicPartitionSequence n (N - 1))
  let coeff : ℕ → ℝ := fun i ↦
    H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))
  have hconst :
      Integrable (fun _ : ℝ ↦ cLast) ν := by
    exact integrableOn_const hμfinite
  have htermInt :
      ∀ i ∈ Finset.range (N - 1),
        Integrable
          (fun s : ℝ ↦
            coeff i *
              Set.indicator
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                (fun _ ↦ (1 : ℝ)) s)
          ν := by
    intro i hi
    exact ((integrableOn_const (C := (1 : ℝ)) hμfinite).indicator measurableSet_Icc).const_mul (coeff i)
  have hsum :
      Integrable
        (fun s : ℝ ↦
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              Set.indicator
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                (fun _ ↦ (1 : ℝ)) s)
        ν := by
    exact integrable_finsetSum _ htermInt
  have hτ :
      ∀ i ∈ Finset.range (N - 1),
        (dyadicPartitionSequence n (i + 1) : ℝ) ≤ T := by
    intro i hi
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    have hi_succ_lt : i + 1 < (N - 1) + 1 := Nat.succ_lt_succ hi_lt
    have hN : 0 < N := by
      exact lt_of_lt_of_le (Nat.zero_lt_succ i)
        (le_trans (Nat.succ_le_of_lt hi_lt) (Nat.sub_le _ _))
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    have hi' : i + 1 < N := by
      simpa [hN_eq] using hi_succ_lt
    exact le_of_lt ((lt_partitionBoundIndex_iff dyadicPartitionSequence n _ T).mp hi')
  have htermEval :
      ∀ i ∈ Finset.range (N - 1),
        ∫ s,
            coeff i *
              Set.indicator
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                (fun _ ↦ (1 : ℝ)) s ∂ν =
          coeff i * μ.real (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
    intro i hi
    calc
      ∫ s,
          coeff i *
            Set.indicator
              (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
              (fun _ ↦ (1 : ℝ)) s ∂ν
          = coeff i *
              ∫ s,
                Set.indicator
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                  (fun _ ↦ (1 : ℝ)) s ∂ν := by
              rw [integral_const_mul]
      _ = coeff i *
            ∫ s in Set.Icc (0 : ℝ) T,
              Set.indicator
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                (fun _ ↦ (1 : ℝ)) s ∂μ := by
              rfl
      _ = coeff i * μ.real (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
              rw [setIntegral_indicatorIcc_eq_intervalMass (μ := μ) (hτ i hi)]
  -- Proof comment: expand the staircase into its constant part and finitely many prefix
  -- indicators, then evaluate each basis integral by the anchored interval-mass formula.
  calc
    ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s ∂μ
        = ∫ s,
            (fun t ↦
              cLast +
                Finset.sum (Finset.range (N - 1)) fun i ↦
                  coeff i *
                    Set.indicator
                      (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                      (fun _ ↦ (1 : ℝ)) t) s ∂ν := by
            rfl
    _ = ∫ s, (fun _ : ℝ ↦ cLast) s ∂ν +
          ∫ s,
            Finset.sum (Finset.range (N - 1)) fun i ↦
              coeff i *
                Set.indicator
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                  (fun _ ↦ (1 : ℝ)) s ∂ν := by
            change
              ∫ s,
                ((fun _ : ℝ ↦ cLast) s +
                  Finset.sum (Finset.range (N - 1)) fun i ↦
                    coeff i *
                      Set.indicator
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                        (fun _ ↦ (1 : ℝ)) s) ∂ν =
                _ + _
            rw [integral_add hconst hsum]
    _ = cLast * μ.real (Set.Icc (0 : ℝ) T) +
          ∫ s,
            Finset.sum (Finset.range (N - 1)) fun i ↦
              coeff i *
                Set.indicator
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                  (fun _ ↦ (1 : ℝ)) s ∂ν := by
            rw [integral_const, measureReal_restrict_apply_univ]
            simp [ν, cLast, smul_eq_mul, mul_comm]
    _ = cLast * μ.real (Set.Icc (0 : ℝ) T) +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            ∫ s,
              coeff i *
                Set.indicator
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))
                  (fun _ ↦ (1 : ℝ)) s ∂ν := by
            rw [integral_finsetSum _ htermInt]
    _ = cLast * μ.real (Set.Icc (0 : ℝ) T) +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i * μ.real (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact htermEval i hi
    _ = H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1)) *
          μ.real (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) fun i ↦
          (H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))) *
            μ.real (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
            simp [N, cLast, coeff]

/-- The signed covariation mass on an anchored interval is one quarter of the
difference of the two polarized square-variation masses on that interval. -/
private theorem covariationIccMass_eq_polarizedDifference
    {covYY covZZ covYZ : C(NNReal, ℝ)}
    (covariationMeasure : SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ T : NNReal,
        covYZ T =
          signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) covariationMeasure T)
    {μAdd μSub : Measure NNReal}
    (hμAddMass :
      ∀ T : NNReal,
        covYY T + 2 * covYZ T + covZZ T =
          μAdd.real (Set.Icc 0 T))
    (hμSubMass :
      ∀ T : NNReal,
        covYY T - 2 * covYZ T + covZZ T =
          μSub.real (Set.Icc 0 T))
    (τ : NNReal) :
    covariationMeasure (Set.Icc (0 : ℝ) τ) =
      (1 / 4 : ℝ) *
        ((Measure.map ((↑) : NNReal → ℝ) μAdd).real (Set.Icc (0 : ℝ) τ) -
          (Measure.map ((↑) : NNReal → ℝ) μSub).real (Set.Icc (0 : ℝ) τ)) := by
  have hcov :
      covariationMeasure (Set.Icc (0 : ℝ) τ) = covYZ τ := by
    rw [hcovariationMeasure τ, signedLebesgueStieltjesIntegralUpTo_one_eq_apply]
  have hAddMap :
      (Measure.map ((↑) : NNReal → ℝ) μAdd).real (Set.Icc (0 : ℝ) τ) =
        covYY τ + 2 * covYZ τ + covZZ τ := by
    rw [mapNNRealMeasure_real_Icc_eq, ← hμAddMass τ]
  have hSubMap :
      (Measure.map ((↑) : NNReal → ℝ) μSub).real (Set.Icc (0 : ℝ) τ) =
        covYY τ - 2 * covYZ τ + covZZ τ := by
    rw [mapNNRealMeasure_real_Icc_eq, ← hμSubMass τ]
  -- Proof comment: after rewriting the signed interval mass as `covYZ τ`, polarization reduces
  -- the quarter-difference of the plus/minus square masses to the mixed covariation term.
  calc
    covariationMeasure (Set.Icc (0 : ℝ) τ) = covYZ τ := hcov
    _ =
      (1 / 4 : ℝ) *
        ((covYY τ + 2 * covYZ τ + covZZ τ) -
          (covYY τ - 2 * covYZ τ + covZZ τ)) := by
            ring
    _ =
      (1 / 4 : ℝ) *
        ((Measure.map ((↑) : NNReal → ℝ) μAdd).real (Set.Icc (0 : ℝ) τ) -
          (Measure.map ((↑) : NNReal → ℝ) μSub).real (Set.Icc (0 : ℝ) τ)) := by
            rw [hAddMap, hSubMap]

/-- Integrating the dyadic prefix staircase against a signed
Stieltjes measure on `[0,T]` expands into anchored signed interval masses. -/
private theorem signedLebesgueStieltjesIntegralUpTo_dyadicPrefixStaircase_eq_massSum
    (H : NNReal → ℝ) (T : NNReal) (n : ℕ) (μ : SignedMeasure ℝ) :
    signedLebesgueStieltjesIntegralUpTo
        (dyadicPrefixStaircase H T n)
        μ
        T =
      H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1)) *
          μ (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) fun i ↦
          (H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))) *
            μ (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
  let cLast : ℝ := by
    exact H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1))
  let coeff : ℕ → ℝ := fun i ↦
    H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))
  have hTmass :
      μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) T) -
          μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) T) =
        μ (Set.Icc (0 : ℝ) T) := by
    have happly :
        μ.toJordanDecomposition.toSignedMeasure (Set.Icc (0 : ℝ) T) =
          μ (Set.Icc (0 : ℝ) T) :=
      congrArg (fun s : SignedMeasure ℝ => s (Set.Icc (0 : ℝ) T))
        (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
    simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply, measureReal_def,
      measurableSet_Icc] using happly
  have hImass :
      ∀ i : ℕ,
        μ.toJordanDecomposition.posPart.real
              (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) -
            μ.toJordanDecomposition.negPart.real
              (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) =
          μ (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
    intro i
    have happly :
        μ.toJordanDecomposition.toSignedMeasure
            (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) =
          μ (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) :=
      congrArg
        (fun s : SignedMeasure ℝ =>
          s (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))
        (SignedMeasure.toSignedMeasure_toJordanDecomposition μ)
    simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply, measureReal_def,
      measurableSet_Icc] using happly
  -- Proof comment: evaluate the positive and negative Jordan parts by the ordinary staircase
  -- mass-sum formula and recombine each anchored interval mass back into the signed mass of `μ`.
  rw [signedLebesgueStieltjesIntegralUpTo_eq,
    setIntegral_dyadicPrefixStaircase_eq_massSum
      (μ := μ.toJordanDecomposition.posPart) (hμfinite := measure_ne_top _ _),
    setIntegral_dyadicPrefixStaircase_eq_massSum
      (μ := μ.toJordanDecomposition.negPart) (hμfinite := measure_ne_top _ _)]
  calc
    (cLast * μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
          coeff i *
            μ.toJordanDecomposition.posPart.real
              (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) -
        (cLast * μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) T) +
          Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
            coeff i *
              μ.toJordanDecomposition.negPart.real
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))))
        =
      cLast *
          (μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) T) -
            μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) T)) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
          coeff i *
            (μ.toJordanDecomposition.posPart.real
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) -
              μ.toJordanDecomposition.negPart.real
                (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))) := by
          have hsum :
              Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦
                    coeff i *
                      μ.toJordanDecomposition.posPart.real
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) -
                Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦
                    coeff i *
                      μ.toJordanDecomposition.negPart.real
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) =
              Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                (fun i ↦
                  coeff i *
                    (μ.toJordanDecomposition.posPart.real
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) -
                      μ.toJordanDecomposition.negPart.real
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
          calc
            (cLast * μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) T) +
                Finset.sum
                  (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦
                    coeff i *
                      μ.toJordanDecomposition.posPart.real
                        (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))) -
                (cLast * μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) T) +
                  Finset.sum
                    (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                    (fun i ↦
                      coeff i *
                        μ.toJordanDecomposition.negPart.real
                          (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))) =
              cLast *
                  (μ.toJordanDecomposition.posPart.real (Set.Icc (0 : ℝ) T) -
                    μ.toJordanDecomposition.negPart.real (Set.Icc (0 : ℝ) T)) +
                (Finset.sum
                    (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                    (fun i ↦
                      coeff i *
                        μ.toJordanDecomposition.posPart.real
                          (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) -
                  Finset.sum
                    (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                    (fun i ↦
                      coeff i *
                        μ.toJordanDecomposition.negPart.real
                          (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)))) := by
                ring
            _ = _ := by rw [hsum]
    _ =
      cLast * μ (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
          coeff i * μ (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) := by
          simp [hTmass, hImass]
    _ = H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1)) *
          μ (Set.Icc (0 : ℝ) T) +
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) fun i ↦
          (H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))) *
            μ (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) := by
          simp [cLast, coeff]

/-- Integrating the dyadic prefix staircase against the signed covariation measure gives
one quarter of the difference of its integrals against the two square-variation
measures when their anchored interval masses satisfy polarization. -/
private theorem dyadicPrefixStaircase_polarizedDifference
    (H : NNReal → ℝ)
    {covYY covZZ covYZ : C(NNReal, ℝ)}
    (covariationMeasure : SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ T : NNReal,
        covYZ T =
          signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) covariationMeasure T)
    {μAdd μSub : Measure NNReal}
    (hμAddMass :
      ∀ T : NNReal,
        covYY T + 2 * covYZ T + covZZ T =
          μAdd.real (Set.Icc 0 T))
    (hμSubMass :
      ∀ T : NNReal,
        covYY T - 2 * covYZ T + covZZ T =
          μSub.real (Set.Icc 0 T))
    (hμAddFinite : ∀ T : NNReal, μAdd (Set.Icc 0 T) ≠ ⊤)
    (hμSubFinite : ∀ T : NNReal, μSub (Set.Icc 0 T) ≠ ⊤)
    (T : NNReal) (n : ℕ) :
    signedLebesgueStieltjesIntegralUpTo
        (dyadicPrefixStaircase H T n)
        covariationMeasure
        T =
      (1 / 4 : ℝ) *
        ((∫ s in Set.Icc (0 : ℝ) T,
            dyadicPrefixStaircase H T n s ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
          (∫ s in Set.Icc (0 : ℝ) T,
            dyadicPrefixStaircase H T n s ∂(Measure.map ((↑) : NNReal → ℝ) μSub))) := by
  let cLast : ℝ := by
    exact H (dyadicPartitionSequence n (partitionBoundIndex dyadicPartitionSequence n T - 1))
  let coeff : ℕ → ℝ := fun i ↦
    H (dyadicPartitionSequence n i) - H (dyadicPartitionSequence n (i + 1))
  let addMass : NNReal → ℝ := fun τ ↦
    (Measure.map ((↑) : NNReal → ℝ) μAdd).real (Set.Icc (0 : ℝ) τ)
  let subMass : NNReal → ℝ := fun τ ↦
    (Measure.map ((↑) : NNReal → ℝ) μSub).real (Set.Icc (0 : ℝ) τ)
  have hμAddMapFinite :
      (Measure.map ((↑) : NNReal → ℝ) μAdd) (Set.Icc (0 : ℝ) T) ≠ ⊤ := by
    have hpre :
        ((↑) : NNReal → ℝ) ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T := by
      ext x
      simp
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Icc]
    simpa [hpre] using hμAddFinite T
  have hμSubMapFinite :
      (Measure.map ((↑) : NNReal → ℝ) μSub) (Set.Icc (0 : ℝ) T) ≠ ⊤ := by
    have hpre :
        ((↑) : NNReal → ℝ) ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T := by
      ext x
      simp
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Icc]
    simpa [hpre] using hμSubFinite T
  have hTop :
      covariationMeasure (Set.Icc (0 : ℝ) T) =
        (1 / 4 : ℝ) * (addMass T - subMass T) := by
    simpa [addMass, subMass] using
      covariationIccMass_eq_polarizedDifference
        (covariationMeasure := covariationMeasure)
        (covYY := covYY) (covZZ := covZZ) (covYZ := covYZ)
        hcovariationMeasure hμAddMass hμSubMass T
  have hTerm :
      ∀ i : ℕ,
        covariationMeasure (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ)) =
          (1 / 4 : ℝ) *
            (addMass (dyadicPartitionSequence n (i + 1)) -
              subMass (dyadicPartitionSequence n (i + 1))) := by
    intro i
    simpa [addMass, subMass] using
      covariationIccMass_eq_polarizedDifference
        (covariationMeasure := covariationMeasure)
        (covYY := covYY) (covZZ := covZZ) (covYZ := covYZ)
        hcovariationMeasure hμAddMass hμSubMass (dyadicPartitionSequence n (i + 1))
  have hsum :
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
        coeff i * covariationMeasure (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) =
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1)) (fun i ↦
        coeff i *
          ((1 / 4 : ℝ) *
            (addMass (dyadicPartitionSequence n (i + 1)) -
              subMass (dyadicPartitionSequence n (i + 1))))) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hTerm i]
  -- Proof comment: rewrite the signed staircase integral and both mapped-measure staircase
  -- integrals by the same anchored-mass basis and then apply polarization coefficientwise.
  rw [signedLebesgueStieltjesIntegralUpTo_dyadicPrefixStaircase_eq_massSum,
    setIntegral_dyadicPrefixStaircase_eq_massSum
      (μ := Measure.map ((↑) : NNReal → ℝ) μAdd) (hμfinite := hμAddMapFinite),
    setIntegral_dyadicPrefixStaircase_eq_massSum
      (μ := Measure.map ((↑) : NNReal → ℝ) μSub) (hμfinite := hμSubMapFinite)]
  have hmass :
      cLast * covariationMeasure (Set.Icc (0 : ℝ) T) +
          Finset.sum
            (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
            (fun i ↦
              coeff i *
                covariationMeasure
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) =
        (1 / 4 : ℝ) *
          ((cLast * addMass T +
                Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦ coeff i * addMass (dyadicPartitionSequence n (i + 1)))) -
            (cLast * subMass T +
                Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦ coeff i * subMass (dyadicPartitionSequence n (i + 1))))) := by
    calc
      cLast * covariationMeasure (Set.Icc (0 : ℝ) T) +
          Finset.sum
            (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
            (fun i ↦
              coeff i *
                covariationMeasure
                  (Set.Icc (0 : ℝ) (dyadicPartitionSequence n (i + 1) : ℝ))) =
        cLast * ((1 / 4 : ℝ) * (addMass T - subMass T)) +
          Finset.sum
            (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
            (fun i ↦
              coeff i *
                ((1 / 4 : ℝ) *
                  (addMass (dyadicPartitionSequence n (i + 1)) -
                    subMass (dyadicPartitionSequence n (i + 1))))) := by
            rw [hTop, hsum]
      _ =
        (1 / 4 : ℝ) *
          ((cLast * addMass T +
                Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦ coeff i * addMass (dyadicPartitionSequence n (i + 1)))) -
            (cLast * subMass T +
                Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                  (fun i ↦ coeff i * subMass (dyadicPartitionSequence n (i + 1))))) := by
            calc
              cLast * ((1 / 4 : ℝ) * (addMass T - subMass T)) +
                  Finset.sum
                    (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                    (fun i ↦
                      coeff i *
                        ((1 / 4 : ℝ) *
                          (addMass (dyadicPartitionSequence n (i + 1)) -
                            subMass (dyadicPartitionSequence n (i + 1))))) =
                cLast * addMass T * (1 / 4 : ℝ) +
                  cLast * subMass T * (-1 / 4 : ℝ) +
                  Finset.sum
                    (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                    (fun i ↦
                      coeff i * addMass (dyadicPartitionSequence n (i + 1)) * (1 / 4 : ℝ) +
                        coeff i * subMass (dyadicPartitionSequence n (i + 1)) * (-1 / 4 : ℝ)) := by
                  ring_nf
              _ =
                cLast * addMass T * (1 / 4 : ℝ) +
                  cLast * subMass T * (-1 / 4 : ℝ) +
                  (Finset.sum
                      (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                      (fun i ↦ coeff i * addMass (dyadicPartitionSequence n (i + 1)))) *
                    (1 / 4 : ℝ) +
                  (Finset.sum
                      (Finset.range (partitionBoundIndex dyadicPartitionSequence n T - 1))
                      (fun i ↦ coeff i * subMass (dyadicPartitionSequence n (i + 1)))) *
                    (-1 / 4 : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
                  ring_nf
              _ = _ := by
                  ring_nf
  simpa [cLast, coeff, addMass, subMass] using hmass

/-- On `[0,T]`, the dyadic prefix staircases converge pointwise to the
continuous weight by predecessor-point convergence. -/
private theorem dyadicPrefixStaircase_tendsto_pointwise
    (H : NNReal → ℝ) (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    (T : NNReal) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Tendsto (fun n : ℕ ↦ dyadicPrefixStaircase H T n s) atTop (nhds (H s.toNNReal)) := by
  have hHNN : Continuous H := by
    -- Proof comment: the real-variable continuity assumption restricts to continuity of `H` on
    -- `NNReal`.
    convert hH.comp NNReal.continuous_coe using 1
    ext t
    simp
  have hrewrite :
      (fun n : ℕ ↦ dyadicPrefixStaircase H T n s) =
        fun n : ℕ ↦ H (TimePartition.dyadicBoundaryPoint s.toNNReal n) := by
    -- Proof comment: on `[0, T]`, each staircase value is the predecessor-point sample of `H`.
    funext n
    exact dyadicPrefixStaircase_eq_partitionPredecessorPoint H T n hs
  rw [hrewrite]
  -- Proof comment: the predecessor points converge back to `s.toNNReal`, and continuity of `H`
  -- transports that convergence to the function values.
  exact hHNN.continuousAt.tendsto.comp
    (TimePartition.tendsto_dyadicBoundaryPoint s.toNNReal)

/-- Continuity on the compact interval `[0,T]` provides one common
dominating constant for the dyadic prefix staircases and for the limit weight. -/
private theorem dyadicPrefixStaircase_abs_le
    (H : NNReal → ℝ) (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    (T : NNReal) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T, |dyadicPrefixStaircase H T n s| ≤ C) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, |H s.toNNReal| ≤ C := by
  have hHNN : Continuous H := by
    -- Proof comment: the real-variable continuity assumption restricts back to continuity of `H`
    -- on `NNReal`.
    convert hH.comp NNReal.continuous_coe using 1
    ext s
    simp
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : NNReal) T, ‖H u‖ ≤ C :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).exists_bound_of_continuousOn
      hHNN.continuousOn
  have hC_nonneg : 0 ≤ C := by
    have hzero : ‖H 0‖ ≤ C := hC 0 (by simp : (0 : NNReal) ∈ Set.Icc (0 : NNReal) T)
    exact le_trans (by simp) hzero
  refine ⟨C, hC_nonneg, ?_, ?_⟩
  · intro n s hs
    have hpred_mem :
        TimePartition.dyadicBoundaryPoint s.toNNReal n ∈ Set.Icc (0 : NNReal) T := by
      refine ⟨bot_le, ?_⟩
      have hs_le : (s.toNNReal : ℝ) ≤ T := by
        simpa [Real.toNNReal_of_nonneg hs.1] using hs.2
      exact le_trans
        (dyadicPartitionPredecessorPoint_le_time n s.toNNReal)
        (by exact_mod_cast hs_le)
    -- Proof comment: each staircase value is a predecessor-point sample of `H`, and those
    -- predecessor points stay inside the same compact interval `[0,T]`.
    rw [dyadicPrefixStaircase_eq_partitionPredecessorPoint H T n hs]
    simpa [Real.norm_eq_abs] using hC _ hpred_mem
  · intro s hs
    have hsNN : s.toNNReal ∈ Set.Icc (0 : NNReal) T := by
      refine ⟨bot_le, ?_⟩
      have hs_le : (s.toNNReal : ℝ) ≤ T := by
        simpa [Real.toNNReal_of_nonneg hs.1] using hs.2
      exact_mod_cast hs_le
    simpa [Real.norm_eq_abs] using hC _ hsNN

/-- Against a finite measure on `Set.Icc (0 : ℝ) T`, the dyadic
prefix staircases converge in integral to the continuous weight. -/
private theorem tendsto_setIntegral_dyadicPrefixStaircase_of_continuous
    (H : NNReal → ℝ) (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    (μ : Measure ℝ) (T : NNReal) (hμfinite : μ (Set.Icc (0 : ℝ) T) ≠ ⊤) :
    Tendsto
      (fun n ↦ ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s ∂μ)
      atTop
      (nhds (∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ∂μ)) := by
  let ν : Measure ℝ := μ.restrict (Set.Icc (0 : ℝ) T)
  obtain ⟨C, hC_nonneg, hbound, _hlimitBound⟩ := dyadicPrefixStaircase_abs_le H hH T
  have hmeas :
      ∀ n : ℕ, AEStronglyMeasurable (fun s : ℝ ↦ dyadicPrefixStaircase H T n s) ν := by
    intro n
    exact (measurable_dyadicPrefixStaircase H T n).aestronglyMeasurable
  have hboundAE :
      ∀ n : ℕ, ∀ᵐ s ∂ν, ‖dyadicPrefixStaircase H T n s‖ ≤ (fun _ : ℝ ↦ C) s := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [Real.norm_eq_abs] using hbound n s hs
  have hlimAE :
      ∀ᵐ s ∂ν, Tendsto (fun n : ℕ ↦ dyadicPrefixStaircase H T n s) atTop (nhds (H s.toNNReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact dyadicPrefixStaircase_tendsto_pointwise H hH T hs
  -- Proof comment: on the restricted finite measure `ν`, the dyadic staircases are uniformly
  -- bounded and converge pointwise on the whole support, so dominated convergence identifies the
  -- limiting integral.
  simpa [ν] using
    (MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ C) hmeas (integrableOn_const (C := C) hμfinite) hboundAE hlimAE)

/-- A continuous weight together with a signed-measure realization of a
quadratic covariation path can be rewritten through the polarization measures of the self- and
mixed-covariation witnesses. -/
private theorem signedLebesgueStieltjesIntegralUpTo_eq_polarizedDifference
    (H : NNReal → ℝ)
    {covYY covZZ covYZ : C(NNReal, ℝ)}
    (covariationMeasure : SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ T : NNReal,
        covYZ T =
          signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) covariationMeasure T)
    {μAdd μSub : Measure NNReal}
    (hμAddMass :
      ∀ T : NNReal,
        covYY T + 2 * covYZ T + covZZ T =
          μAdd.real (Set.Icc 0 T))
    (hμSubMass :
      ∀ T : NNReal,
        covYY T - 2 * covYZ T + covZZ T =
          μSub.real (Set.Icc 0 T))
    (hμAddFinite : ∀ T : NNReal, μAdd (Set.Icc 0 T) ≠ ⊤)
    (hμSubFinite : ∀ T : NNReal, μSub (Set.Icc 0 T) ≠ ⊤)
    (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    (T : NNReal) :
    signedLebesgueStieltjesIntegralUpTo
        (fun s ↦ H s.toNNReal)
        covariationMeasure
        T =
      (1 / 4 : ℝ) *
        ((∫ s in Set.Icc 0 T, H s ∂μAdd) -
          ∫ s in Set.Icc 0 T, H s ∂μSub) := by
  have hμAddMapFinite :
      (Measure.map ((↑) : NNReal → ℝ) μAdd) (Set.Icc (0 : ℝ) T) ≠ ⊤ := by
    have hpre :
        ((↑) : NNReal → ℝ) ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T := by
      ext x
      simp
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Icc]
    simpa [hpre] using hμAddFinite T
  have hμSubMapFinite :
      (Measure.map ((↑) : NNReal → ℝ) μSub) (Set.Icc (0 : ℝ) T) ≠ ⊤ := by
    have hpre :
        ((↑) : NNReal → ℝ) ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T := by
      ext x
      simp
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Icc]
    simpa [hpre] using hμSubFinite T
  have hSignedLim :
      Tendsto
        (fun n ↦
          signedLebesgueStieltjesIntegralUpTo
            (dyadicPrefixStaircase H T n)
            covariationMeasure
            T)
        atTop
        (nhds
          (signedLebesgueStieltjesIntegralUpTo
            (fun s ↦ H s.toNNReal)
            covariationMeasure
            T)) := by
    -- Proof comment: apply dominated convergence separately to the positive and negative Jordan
    -- parts of the signed measure and then reassemble them by subtraction.
    have hPos :
        Tendsto
          (fun n ↦
            ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
              ∂covariationMeasure.toJordanDecomposition.posPart)
          atTop
          (nhds
            (∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
              ∂covariationMeasure.toJordanDecomposition.posPart)) :=
      tendsto_setIntegral_dyadicPrefixStaircase_of_continuous H hH
        covariationMeasure.toJordanDecomposition.posPart T (measure_ne_top _ _)
    have hNeg :
        Tendsto
          (fun n ↦
            ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
              ∂covariationMeasure.toJordanDecomposition.negPart)
          atTop
          (nhds
            (∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
              ∂covariationMeasure.toJordanDecomposition.negPart)) :=
      tendsto_setIntegral_dyadicPrefixStaircase_of_continuous H hH
        covariationMeasure.toJordanDecomposition.negPart T (measure_ne_top _ _)
    simpa [signedLebesgueStieltjesIntegralUpTo_eq] using hPos.sub hNeg
  have hAddLim :
      Tendsto
        (fun n ↦
          ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
            ∂(Measure.map ((↑) : NNReal → ℝ) μAdd))
        atTop
        (nhds
          (∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
            ∂(Measure.map ((↑) : NNReal → ℝ) μAdd))) :=
    tendsto_setIntegral_dyadicPrefixStaircase_of_continuous H hH
      (Measure.map ((↑) : NNReal → ℝ) μAdd) T hμAddMapFinite
  have hSubLim :
      Tendsto
        (fun n ↦
          ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
            ∂(Measure.map ((↑) : NNReal → ℝ) μSub))
        atTop
        (nhds
          (∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
            ∂(Measure.map ((↑) : NNReal → ℝ) μSub))) :=
    tendsto_setIntegral_dyadicPrefixStaircase_of_continuous H hH
      (Measure.map ((↑) : NNReal → ℝ) μSub) T hμSubMapFinite
  have hPolarizedLim :
      Tendsto
        (fun n ↦
          signedLebesgueStieltjesIntegralUpTo
            (dyadicPrefixStaircase H T n)
            covariationMeasure
            T)
        atTop
        (nhds
          ((1 / 4 : ℝ) *
            ((∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
                ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
              ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
                ∂(Measure.map ((↑) : NNReal → ℝ) μSub)))) := by
    have hMap :
        Tendsto
          (fun n ↦
            (1 / 4 : ℝ) *
              ((∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
                  ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
                ∫ s in Set.Icc (0 : ℝ) T, dyadicPrefixStaircase H T n s
                  ∂(Measure.map ((↑) : NNReal → ℝ) μSub)))
          atTop
          (nhds
            ((1 / 4 : ℝ) *
              ((∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
                  ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
                ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
                  ∂(Measure.map ((↑) : NNReal → ℝ) μSub)))) := by
      simpa using (hAddLim.sub hSubLim).const_mul (1 / 4 : ℝ)
    refine hMap.congr' ?_
    filter_upwards with n
    exact (dyadicPrefixStaircase_polarizedDifference
      H covariationMeasure hcovariationMeasure hμAddMass hμSubMass
      hμAddFinite hμSubFinite T n).symm
  have hPolarizedEq :
      signedLebesgueStieltjesIntegralUpTo
          (fun s ↦ H s.toNNReal)
          covariationMeasure
          T =
        (1 / 4 : ℝ) *
          ((∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
              ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
            ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
              ∂(Measure.map ((↑) : NNReal → ℝ) μSub)) :=
    tendsto_nhds_unique hSignedLim hPolarizedLim
  have hMapAddIntegral :
      ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ∂(Measure.map ((↑) : NNReal → ℝ) μAdd) =
        ∫ s in Set.Icc 0 T, H s ∂μAdd := by
    calc
      ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)
          =
        ∫ s : ℝ, Set.indicator (Set.Icc (0 : ℝ) T) (fun s ↦ H s.toNNReal) s
          ∂(Measure.map ((↑) : NNReal → ℝ) μAdd) := by
            rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      _ =
        ∫ s : NNReal,
          Set.indicator (Set.Icc (0 : ℝ) T) (fun s ↦ H s.toNNReal) (s : ℝ) ∂μAdd := by
            rw [NNReal.isClosedEmbedding_coe.integral_map]
      _ = ∫ s : NNReal, Set.indicator (Set.Icc 0 T) H s ∂μAdd := by
            refine integral_congr_ae ?_
            filter_upwards with s
            by_cases hsT : s ≤ T
            · simp [Set.indicator, hsT]
            · simp [Set.indicator, hsT]
      _ = ∫ s in Set.Icc 0 T, H s ∂μAdd := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc]
  have hMapSubIntegral :
      ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ∂(Measure.map ((↑) : NNReal → ℝ) μSub) =
        ∫ s in Set.Icc 0 T, H s ∂μSub := by
    calc
      ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ∂(Measure.map ((↑) : NNReal → ℝ) μSub)
          =
        ∫ s : ℝ, Set.indicator (Set.Icc (0 : ℝ) T) (fun s ↦ H s.toNNReal) s
          ∂(Measure.map ((↑) : NNReal → ℝ) μSub) := by
            rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      _ =
        ∫ s : NNReal,
          Set.indicator (Set.Icc (0 : ℝ) T) (fun s ↦ H s.toNNReal) (s : ℝ) ∂μSub := by
            rw [NNReal.isClosedEmbedding_coe.integral_map]
      _ = ∫ s : NNReal, Set.indicator (Set.Icc 0 T) H s ∂μSub := by
            refine integral_congr_ae ?_
            filter_upwards with s
            by_cases hsT : s ≤ T
            · simp [Set.indicator, hsT]
            · simp [Set.indicator, hsT]
      _ = ∫ s in Set.Icc 0 T, H s ∂μSub := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc]
  -- Proof comment: the levelwise polarized identity pins down the signed limit on the real line,
  -- and the final `integral_map` rewrite transports that limit back to the original `NNReal`
  -- interval integrals.
  calc
    signedLebesgueStieltjesIntegralUpTo
        (fun s ↦ H s.toNNReal)
        covariationMeasure
        T =
      (1 / 4 : ℝ) *
        ((∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
            ∂(Measure.map ((↑) : NNReal → ℝ) μAdd)) -
          ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal
            ∂(Measure.map ((↑) : NNReal → ℝ) μSub)) := hPolarizedEq
    _ =
      (1 / 4 : ℝ) *
        ((∫ s in Set.Icc 0 T, H s ∂μAdd) -
          ∫ s in Set.Icc 0 T, H s ∂μSub) := by
            rw [hMapAddIntegral, hMapSubIntegral]

/-- A continuous weight together with continuous self- and mixed
quadratic-covariation witnesses identifies the weighted dyadic mixed sums with the corresponding
signed Lebesgue--Stieltjes integral. -/
theorem
    tendsto_dyadicWeightedCovariationSum_signedStieltjes
    (H : NNReal → ℝ) {Y Z covYY covZZ covYZ : C(NNReal, ℝ)}
    (hYY : HasQuadraticCovariationAlong Y Y covYY)
    (hZZ : HasQuadraticCovariationAlong Z Z covZZ)
    (hYZ : HasQuadraticCovariationAlong Y Z covYZ)
    (covariationMeasure : SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ T : NNReal,
        covYZ T =
          signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) covariationMeasure T)
    (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    (T : NNReal) :
    Tendsto
      (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
      atTop
      (nhds
        (signedLebesgueStieltjesIntegralUpTo
          (fun s ↦ H s.toNNReal)
          covariationMeasure
          T)) := by
  let covAdd : C(NNReal, ℝ) := covYY + (2 : ℝ) • covYZ + covZZ
  let covSub : C(NNReal, ℝ) := covYY - (2 : ℝ) • covYZ + covZZ
  have hSqYY : HasSquareVariationAlong Y covYY :=
    hasSquareVariationAlong_of_hasQuadraticCovariationAlong_self hYY
  have hSqZZ : HasSquareVariationAlong Z covZZ :=
    hasSquareVariationAlong_of_hasQuadraticCovariationAlong_self hZZ
  have hAdd : HasSquareVariationAlong (Y + Z) covAdd := by
    -- Proof comment: the plus path carries the canonical polarized square-variation witness.
    have hcoe : (covAdd : NNReal → ℝ) =
        (fun t ↦ covYY t + 2 * covYZ t + covZZ t) := by
      funext t
      simp only [covAdd, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
    rw [hcoe]
    exact HasSquareVariationAlong.add_of_covariation hSqYY hSqZZ hYZ
  have hSub : HasSquareVariationAlong (Y - Z) covSub := by
    -- Proof comment: the minus path is handled by the corresponding subtraction witness.
    have hcoe : (covSub : NNReal → ℝ) =
        (fun t ↦ covYY t - 2 * covYZ t + covZZ t) := by
      funext t
      simp only [covSub, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
    rw [hcoe]
    exact HasSquareVariationAlong.sub_of_covariation hSqYY hSqZZ hYZ
  let μAdd : Measure NNReal := squareVariationStieltjesMeasure hAdd
  let μSub : Measure NNReal := squareVariationStieltjesMeasure hSub
  have hHNN : Continuous H := by
    -- Proof comment: the assumed continuous real extension restricts back to a continuous
    -- `NNReal`-weight.
    convert hH.comp NNReal.continuous_coe using 1
    ext s
    simp
  have hAddLim :
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum H (Y + Z) T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, H s ∂μAdd)) := by
    simpa [μAdd] using tendsto_weightedDyadicSquareVariationSum_of_continuous H hHNN hAdd T
  have hSubLim :
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum H (Y - Z) T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, H s ∂μSub)) := by
    simpa [μSub] using tendsto_weightedDyadicSquareVariationSum_of_continuous H hHNN hSub T
  have hPolarized :
      Tendsto
        (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
        atTop
        (nhds
          ((1 / 4 : ℝ) *
            ((∫ s in Set.Icc 0 T, H s ∂μAdd) -
              ∫ s in Set.Icc 0 T, H s ∂μSub))) := by
    have hMap :
        Tendsto
          (fun n ↦
            (1 / 4 : ℝ) *
              (weightedDyadicSquareVariationSum H (Y + Z) T n -
                weightedDyadicSquareVariationSum H (Y - Z) T n))
          atTop
          (nhds
            ((1 / 4 : ℝ) *
              ((∫ s in Set.Icc 0 T, H s ∂μAdd) -
                ∫ s in Set.Icc 0 T, H s ∂μSub))) := by
      simpa using (hAddLim.sub hSubLim).const_mul (1 / 4 : ℝ)
    refine hMap.congr' ?_
    filter_upwards with n
    exact (dyadicWeightedCovariationSum_eq_polarization
      H Y Z T n).symm
  have hTarget :
      signedLebesgueStieltjesIntegralUpTo
          (fun s ↦ H s.toNNReal)
          covariationMeasure
          T =
        (1 / 4 : ℝ) *
          ((∫ s in Set.Icc 0 T, H s ∂μAdd) -
            ∫ s in Set.Icc 0 T, H s ∂μSub) := by
    refine signedLebesgueStieltjesIntegralUpTo_eq_polarizedDifference
      (covYY := covYY) (covZZ := covZZ) (covYZ := covYZ)
      H covariationMeasure hcovariationMeasure ?_ ?_ ?_ ?_ hH T
    · intro t
      simpa [μAdd, covAdd] using (dyadicSquareVariationMeasure_real_Icc_eq hAdd t).symm
    · intro t
      simpa [μSub, covSub] using (dyadicSquareVariationMeasure_real_Icc_eq hSub t).symm
    · intro t
      simpa [μAdd] using squareVariationStieltjesMeasure_Icc_lt_top hAdd t
    · intro t
      simpa [μSub] using squareVariationStieltjesMeasure_Icc_lt_top hSub t
  -- Proof comment: both the dyadic polarization limit and the signed-measure polarization formula
  -- identify the same target quantity, so the desired convergence is just a final rewrite.
  simpa [hTarget] using hPolarized

/-- If a quadratic covariation path `⟨Y, Z⟩` is represented by a signed Stieltjes measure and the
weight is continuous on `ℝ`, then the canonical pathwise integral against `d⟨Y, Z⟩` agrees with
the corresponding signed Lebesgue--Stieltjes integral once the self-covariation witnesses are
made explicit. -/
theorem pathwiseQuadraticCovariationIntegral_eq_lebesgueStieltjesIntegral
    (H : NNReal → ℝ) {Y Z covYY covZZ covYZ : C(NNReal, ℝ)}
    (hYY : HasQuadraticCovariationAlong Y Y covYY)
    (hZZ : HasQuadraticCovariationAlong Z Z covZZ)
    (hYZ : HasQuadraticCovariationAlong Y Z covYZ)
    (covariationMeasure : SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ T : NNReal,
        covYZ T =
          signedLebesgueStieltjesIntegralUpTo (fun _ ↦ (1 : ℝ)) covariationMeasure T)
    (hH : Continuous fun s : ℝ ↦ H s.toNNReal)
    :
    pathwiseQuadraticCovariationIntegral H Y Z =
      fun T ↦
        signedLebesgueStieltjesIntegralUpTo
          (fun s ↦ H s.toNNReal)
          covariationMeasure
          T := by
  ext T
  have hlim :
      Tendsto
        (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
        atTop
        (nhds
          (signedLebesgueStieltjesIntegralUpTo
            (fun s ↦ H s.toNNReal)
            covariationMeasure
            T)) :=
    tendsto_dyadicWeightedCovariationSum_signedStieltjes
      H hYY hZZ hYZ covariationMeasure hcovariationMeasure hH T
  exact
    pathwiseQuadraticCovariationIntegral_eq_of_tendsto H Y Z T hlim
