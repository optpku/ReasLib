/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation.Weighted
import Mathlib.Tactic.Ring

/-!
# Dyadic integration against quadratic covariation

The pathwise integral against quadratic covariation uses dyadic
sums of products of increments, weighted by the integrand at the
left endpoints. Polarization expresses each weighted mixed sum as
one quarter of the difference of the weighted square sums for the
sum and difference of the paths.

The sums converge at each horizon for continuous weights when both
paths have continuous square variation and their mixed covariation
is continuous. A constant weight of one recovers the covariation
whenever the unweighted sums converge.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

open TimePartition (dyadicPartitionSequence)

/-- The dyadic left-point sum approximating the integral of `H` against the quadratic
covariation of `F` and `G` on `[0, T]`. -/
noncomputable def dyadicQuadraticCovariationIntegralApproximationUpTo
    (H : NNReal → ℝ) (F G : C(NNReal, ℝ)) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
    H (dyadicPartitionSequence n k) *
      (F (partitionNextPointUpTo dyadicPartitionSequence n k T) - F (dyadicPartitionSequence n k)) *
      (G (partitionNextPointUpTo dyadicPartitionSequence n k T) - G (dyadicPartitionSequence n k))

/-- Expanding `dyadicQuadraticCovariationIntegralApproximationUpTo` gives the defining dyadic
left-point sum on `[0, T]`. -/
theorem dyadicQuadraticCovariationIntegralApproximationUpTo_def
    (H : NNReal → ℝ) (F G : C(NNReal, ℝ)) (T : NNReal) (n : ℕ) :
    dyadicQuadraticCovariationIntegralApproximationUpTo H F G T n =
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
        H (dyadicPartitionSequence n k) *
          (F (partitionNextPointUpTo dyadicPartitionSequence n k T) -
            F (dyadicPartitionSequence n k)) *
          (G (partitionNextPointUpTo dyadicPartitionSequence n k T) -
            G (dyadicPartitionSequence n k)) := rfl

/-- The canonical dyadic pathwise integral of `H` against the quadratic covariation of `F` and
`G` is the process obtained by taking the `limUnder` of the left-point mixed-increment sums at
each horizon `T`. -/
noncomputable def pathwiseQuadraticCovariationIntegral
    (H : NNReal → ℝ) (F G : C(NNReal, ℝ)) : NNReal → ℝ :=
  fun T ↦ limUnder atTop (dyadicQuadraticCovariationIntegralApproximationUpTo H F G T)

/-- Evaluating `pathwiseQuadraticCovariationIntegral` gives the `limUnder` of the dyadic
left-point mixed-increment sums at horizon `T`. -/
theorem pathwiseQuadraticCovariationIntegral_def
    (H : NNReal → ℝ) (F G : C(NNReal, ℝ)) (T : NNReal) :
    pathwiseQuadraticCovariationIntegral H F G T =
      limUnder atTop (dyadicQuadraticCovariationIntegralApproximationUpTo H F G T) := rfl

/-- Any concrete limit of the weighted dyadic mixed sums identifies the
canonical pathwise quadratic-covariation integral at the fixed horizon `T`. -/
theorem pathwiseQuadraticCovariationIntegral_eq_of_tendsto
    (H : NNReal → ℝ) (Y Z : C(NNReal, ℝ)) (T : NNReal) {L : ℝ}
    (hlim :
      Tendsto
        (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
        atTop
        (nhds L)) :
    pathwiseQuadraticCovariationIntegral H Y Z T = L := by
  -- Unfold the canonical integral and rewrite the `limUnder` through the genuine limit `hlim`.
  rw [pathwiseQuadraticCovariationIntegral_def, hlim.limUnder_eq]

/-- The weighted mixed dyadic sums are the polarization of the weighted
square-variation sums of `Y + Z` and `Y - Z`. -/
theorem dyadicWeightedCovariationSum_eq_polarization
    (H : NNReal → ℝ) (Y Z : C(NNReal, ℝ)) (T : NNReal) (n : ℕ) :
    dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n =
      (1 / 4 : ℝ) *
        (weightedPartitionSquareVariationSum
            H
            (Y + Z)
            dyadicPartitionSequence
            T
            n -
          weightedPartitionSquareVariationSum
            H
            (Y - Z)
            dyadicPartitionSequence
            T
            n) := by
  let s := Finset.range (partitionBoundIndex dyadicPartitionSequence n T)
  let addTerm : ℕ → ℝ := fun k ↦
    H (dyadicPartitionSequence n k) *
      (((Y + Z) (partitionNextPointUpTo dyadicPartitionSequence n k T) -
          (Y + Z) (dyadicPartitionSequence n k)) ^ 2)
  let subTerm : ℕ → ℝ := fun k ↦
    H (dyadicPartitionSequence n k) *
      (((Y - Z) (partitionNextPointUpTo dyadicPartitionSequence n k T) -
          (Y - Z) (dyadicPartitionSequence n k)) ^ 2)
  have hterm :
      ∀ k ∈ s,
        H (dyadicPartitionSequence n k) *
            (Y (partitionNextPointUpTo dyadicPartitionSequence n k T) -
              Y (dyadicPartitionSequence n k)) *
            (Z (partitionNextPointUpTo dyadicPartitionSequence n k T) -
              Z (dyadicPartitionSequence n k)) =
          (addTerm k - subTerm k) / 4 := by
    intro k hk
    simp only [addTerm, subTerm, ContinuousMap.add_apply, ContinuousMap.sub_apply]
    ring
  calc
    dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n
        = Finset.sum s (fun k ↦ (addTerm k - subTerm k) / 4) := by
            rw [dyadicQuadraticCovariationIntegralApproximationUpTo_def]
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact hterm k (by simpa [s] using hk)
    _ = (Finset.sum s addTerm - Finset.sum s subTerm) / 4 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ =
        (weightedPartitionSquareVariationSum
            H
            (Y + Z)
            dyadicPartitionSequence
            T
            n -
          weightedPartitionSquareVariationSum
            H
            (Y - Z)
            dyadicPartitionSequence
            T
            n) / 4 := by
      have haddSum :
          Finset.sum s addTerm =
            weightedPartitionSquareVariationSum
              H
              (Y + Z)
              dyadicPartitionSequence
              T
              n := by
        rfl
      have hsubSum :
          Finset.sum s subTerm =
            weightedPartitionSquareVariationSum
              H
              (Y - Z)
              dyadicPartitionSequence
              T
              n := by
        rfl
      rw [haddSum, hsubSum]
    _ =
        (1 / 4 : ℝ) *
          (weightedPartitionSquareVariationSum
              H
              (Y + Z)
              dyadicPartitionSequence
              T
              n -
            weightedPartitionSquareVariationSum
              H
              (Y - Z)
              dyadicPartitionSequence
              T
              n) := by
      ring

/-- Continuous weights turn the dyadic mixed-increment sums of `Y` and
`Z` into a genuine limit once continuous self- and mixed-covariation witnesses are available. -/
theorem tendsto_dyadicWeightedCovariationSum
    (H : NNReal → ℝ) (hH : Continuous H)
    {Y Z covYY covZZ covYZ : C(NNReal, ℝ)}
    (hYY : HasQuadraticCovariationAlong Y Y covYY)
    (hZZ : HasQuadraticCovariationAlong Z Z covZZ)
    (hYZ : HasQuadraticCovariationAlong Y Z covYZ)
    (T : NNReal) :
    Tendsto
      (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
      atTop
      (nhds (pathwiseQuadraticCovariationIntegral H Y Z T)) := by
  let covAdd : C(NNReal, ℝ) := covYY + (2 : ℝ) • covYZ + covZZ
  let covSub : C(NNReal, ℝ) := covYY - (2 : ℝ) • covYZ + covZZ
  have hSqYY : HasSquareVariationAlong Y covYY :=
    hasSquareVariationAlong_of_hasQuadraticCovariationAlong_self hYY
  have hSqZZ : HasSquareVariationAlong Z covZZ :=
    hasSquareVariationAlong_of_hasQuadraticCovariationAlong_self hZZ
  have hAdd : HasSquareVariationAlong (Y + Z) covAdd := by
    -- Proof comment: the plus path inherits the canonical polarized square-variation witness.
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
  let L : ℝ :=
    (1 / 4 : ℝ) *
      ((∫ s in Set.Icc 0 T, H s ∂(squareVariationStieltjesMeasure hAdd)) -
        ∫ s in Set.Icc 0 T, H s ∂(squareVariationStieltjesMeasure hSub))
  have hAddLim :
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum H (Y + Z) T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, H s ∂(squareVariationStieltjesMeasure hAdd))) :=
    tendsto_weightedDyadicSquareVariationSum_of_continuous H hH hAdd T
  have hSubLim :
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum H (Y - Z) T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, H s ∂(squareVariationStieltjesMeasure hSub))) :=
    tendsto_weightedDyadicSquareVariationSum_of_continuous H hH hSub T
  have hlim :
      Tendsto
        (fun n ↦ dyadicQuadraticCovariationIntegralApproximationUpTo H Y Z T n)
        atTop
        (nhds L) := by
    have hpol :
        Tendsto
          (fun n ↦
            (1 / 4 : ℝ) *
              (weightedDyadicSquareVariationSum H (Y + Z) T n -
                weightedDyadicSquareVariationSum H (Y - Z) T n))
          atTop
          (nhds L) := by
      -- Proof comment: the plus/minus weighted square-variation limits assemble into the
      -- polarized mixed-increment limit.
      simpa [L] using (hAddLim.sub hSubLim).const_mul (1 / 4 : ℝ)
    refine hpol.congr' ?_
    filter_upwards with n
    -- Proof comment: each dyadic mixed sum is the quarter difference of the plus/minus weighted
    -- square-variation sums.
    simpa [weightedDyadicSquareVariationSum,
      weightedPartitionSquareVariationSum_def] using
      (dyadicWeightedCovariationSum_eq_polarization
        H Y Z T n).symm
  have hcanon :
      pathwiseQuadraticCovariationIntegral H Y Z T = L :=
    pathwiseQuadraticCovariationIntegral_eq_of_tendsto H Y Z T hlim
  simpa [hcanon] using hlim

/-- With constant weight `1`, the canonical pathwise
quadratic-covariation integral recovers the chosen quadratic covariation path. -/
theorem pathwiseQuadraticCovariationIntegral_one_eq
    {Y Z : C(NNReal, ℝ)} {cov : NNReal → ℝ}
    (hcov : HasQuadraticCovariationAlong Y Z cov) :
    pathwiseQuadraticCovariationIntegral (fun _ ↦ (1 : ℝ)) Y Z = cov := by
  ext T
  -- The constant-weight dyadic sums are exactly the defining mixed partition sums from `hcov`.
  apply pathwiseQuadraticCovariationIntegral_eq_of_tendsto
  have hrow :
      dyadicQuadraticCovariationIntegralApproximationUpTo (fun _ ↦ (1 : ℝ)) Y Z T =
        dyadic_quadratic_covariation_sum Y Z T := by
    funext n
    simp only [dyadicQuadraticCovariationIntegralApproximationUpTo_def,
      dyadic_quadratic_covariation_sum, partitionQuadraticCovariationSum, one_mul]
  rw [hrow]
  exact HasQuadraticCovariationAlong.tendsto_partition_sum hcov T
