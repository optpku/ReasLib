/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathwiseIntegral.Euclidean
public import ReasLib.Probability.Process.PathVariation.Covariation
public import ReasLib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pathwise Itô formula in Euclidean space

For a continuous Euclidean path with continuous dyadic quadratic covariations
between its coordinates and a twice continuously differentiable function, the
increment of the function along the path is the dyadic pathwise gradient integral
plus a second-order correction. The correction is half the sum of the second
partial derivatives integrated along the corresponding coordinate covariations.
The proof expands the increments by Taylor's formula and bounds the sum of the
remainders using the dyadic square variations.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open Filter ReasLib
open scoped BigOperators ENNReal Topology

open TimePartition

namespace ProbabilityTheory.PathwiseIto

variable {d : ℕ}

/-- A continuous Euclidean path has continuous dyadic quadratic covariations when every
ordered coordinate pair admits a continuous witness. -/
def HasContinuousQuadraticCovariations (X : VectorPathSpace d) : Prop :=
  ∀ i j : Fin d,
    ∃ cov : C(NNReal, ℝ),
      HasQuadraticCovariationAlong
        (vectorPathComponent X i)
        (vectorPathComponent X j)
        cov

/-- The set of continuous `d`-dimensional paths whose coordinate pairs admit
dyadic quadratic covariations represented by continuous paths. -/
abbrev ContinuousQuadraticCovariationClass (d : ℕ) : Set (VectorPathSpace d) :=
  HasContinuousQuadraticCovariations

/-- Membership in `𝒞_qv^d` is equivalent to having continuous dyadic quadratic covariation witnesses
for every coordinate pair. -/
theorem mem_𝒞_qv_d_iff (X : VectorPathSpace d) :
    X ∈ ContinuousQuadraticCovariationClass d ↔ HasContinuousQuadraticCovariations X :=
  Iff.rfl

/-- Membership in `𝒞_qv^d` is equivalent to choosing a continuous dyadic quadratic-covariation
path for each coordinate pair. -/
theorem mem_𝒞_qv_d_iff_exists_family
    (X : VectorPathSpace d) :
    X ∈ ContinuousQuadraticCovariationClass d ↔
      ∃ cov : Fin d → Fin d → C(NNReal, ℝ),
        ∀ i j : Fin d,
          HasQuadraticCovariationAlong
            (vectorPathComponent X i)
            (vectorPathComponent X j)
            (cov i j) := by
  constructor
  · intro hX
    classical
    choose cov hcov using hX
    exact ⟨cov, hcov⟩
  · rintro ⟨cov, hcov⟩ i j
    exact ⟨cov i j, hcov i j⟩

/-- The dyadic second-order correction sum in the multidimensional pathwise Itô formula on
`[0,T]`. -/
noncomputable def dyadicMultidimensionalItoCorrectionApproximationUpTo
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
      ∑ i : Fin d, ∑ j : Fin d,
          (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) *
            (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
              X (dyadicPartitionSequence n k) i) *
            (X (partitionNextPointUpTo dyadicPartitionSequence n k T) j -
              X (dyadicPartitionSequence n k) j)

/-- Expanding `dyadicMultidimensionalItoCorrectionApproximationUpTo` gives the dyadic second-order
correction sum on `[0,T]`. -/
theorem dyadicMultidimensionalItoCorrectionApproximationUpTo_def
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n =
      (1 / 2 : ℝ) *
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
          ∑ i : Fin d, ∑ j : Fin d,
              (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) *
                (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
                  X (dyadicPartitionSequence n k) i) *
                (X (partitionNextPointUpTo dyadicPartitionSequence n k T) j -
                  X (dyadicPartitionSequence n k) j) := rfl

/-- The quadratic correction in the multidimensional pathwise Itô formula is the sum of the
pairwise pathwise quadratic-covariation integrals of the Hessian entries. -/
noncomputable def pathwiseMultidimensionalItoCorrection
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) : NNReal → ℝ :=
  fun T ↦
    (1 / 2 : ℝ) *
      ∑ i : Fin d, ∑ j : Fin d,
          pathwiseQuadraticCovariationIntegral
            (fun s ↦ (secondPartialDeriv F i j) (X s))
            (vectorPathComponent X i)
            (vectorPathComponent X j)
            T

/-- Expanding `pathwiseMultidimensionalItoCorrection` gives the sum of the pairwise pathwise
quadratic-covariation integrals of the Hessian entries. -/
theorem pathwiseMultidimensionalItoCorrection_def
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) :
    pathwiseMultidimensionalItoCorrection F X T =
      (1 / 2 : ℝ) *
        ∑ i : Fin d, ∑ j : Fin d,
            pathwiseQuadraticCovariationIntegral
              (fun s ↦ (secondPartialDeriv F i j) (X s))
              (vectorPathComponent X i)
              (vectorPathComponent X j)
              T := rfl

/-- The dyadic multidimensional correction is the finite sum of the
pairwise weighted dyadic quadratic-covariation approximations. -/
theorem dyadicItoCorrectionSum_eq_sum_covariationSums
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n =
      (1 / 2 : ℝ) *
        ∑ i : Fin d, ∑ j : Fin d,
          dyadicQuadraticCovariationIntegralApproximationUpTo
            (fun s ↦ (secondPartialDeriv F i j) (X s))
            (vectorPathComponent X i)
            (vectorPathComponent X j)
            T
            n := by
  -- Expand both named approximations to the common mixed-increment summand.
  rw [dyadicMultidimensionalItoCorrectionApproximationUpTo_def]
  simp_rw [dyadicQuadraticCovariationIntegralApproximationUpTo_def, vectorPathComponent_apply]
  -- Reorder the finite sums so the coordinate indices sit outside the partition sum.
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.sum_comm]

/-- Once each pairwise weighted dyadic covariation approximation has a
genuine limit, the multidimensional correction limit follows by finite-sum convergence. -/
theorem pathwiseMultidimensionalItoCorrection_spec_of_pairwise
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal)
    (hpair :
      ∀ i j : Fin d,
        Tendsto
          (fun n ↦
            dyadicQuadraticCovariationIntegralApproximationUpTo
              (fun s ↦ (secondPartialDeriv F i j) (X s))
              (vectorPathComponent X i)
              (vectorPathComponent X j)
              T
              n)
          atTop
          (nhds
            (pathwiseQuadraticCovariationIntegral
              (fun s ↦ (secondPartialDeriv F i j) (X s))
              (vectorPathComponent X i)
              (vectorPathComponent X j)
              T))) :
    Tendsto
      (fun n ↦ dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
      atTop
      (nhds (pathwiseMultidimensionalItoCorrection F X T)) := by
  have hsum :
      Tendsto
        (fun n ↦
          (1 / 2 : ℝ) *
            ∑ i : Fin d, ∑ j : Fin d,
              dyadicQuadraticCovariationIntegralApproximationUpTo
                (fun s ↦ (secondPartialDeriv F i j) (X s))
                (vectorPathComponent X i)
                (vectorPathComponent X j)
                T
                n)
        atTop
        (nhds
          ((1 / 2 : ℝ) *
            ∑ i : Fin d, ∑ j : Fin d,
              pathwiseQuadraticCovariationIntegral
                (fun s ↦ (secondPartialDeriv F i j) (X s))
                (vectorPathComponent X i)
                (vectorPathComponent X j)
                T)) := by
    -- Push the pairwise convergence theorem through the finite coordinate sums and scalar factor.
    refine tendsto_const_nhds.mul ?_
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact tendsto_finsetSum _ fun j _ ↦ hpair i j
  simpa [dyadicItoCorrectionSum_eq_sum_covariationSums,
    pathwiseMultidimensionalItoCorrection_def] using hsum

/-- If `F ∈ C²(ℝ^d)` and `X ∈ 𝒞_qv^d`, then the dyadic second-order correction sums converge to
the quadratic-covariation correction term
`pathwiseMultidimensionalItoCorrection F X T`. -/
theorem pathwiseMultidimensionalItoCorrection_spec
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (hX : X ∈ ContinuousQuadraticCovariationClass d) (T : NNReal) :
    Tendsto
      (fun n ↦ dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
      atTop
      (nhds (pathwiseMultidimensionalItoCorrection F X T)) := by
  rcases (mem_𝒞_qv_d_iff_exists_family X).mp hX with ⟨cov, hcov⟩
  refine pathwiseMultidimensionalItoCorrection_spec_of_pairwise F X T ?_
  intro i j
  -- Each Hessian-entry weight is continuous because `F` is `C²` and `X` is continuous.
  have hWeight : Continuous fun s : NNReal ↦ (secondPartialDeriv F i j) (X s) :=
    (continuous_secondPartialDeriv F hf i j).comp X.continuous
  -- Apply the pairwise dyadic convergence theorem to the chosen coordinate covariation owners.
  simpa using
    tendsto_dyadicWeightedCovariationSum
      (fun s ↦ (secondPartialDeriv F i j) (X s))
      hWeight
      (hcov i i)
      (hcov j j)
      (hcov i j)
      T

/-- The rowwise multidimensional Taylor remainder after subtracting the
left-point gradient term and the left-point quadratic correction term. -/
noncomputable def partitionPathwiseMultidimensionalItoTaylorRemainder
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) : ℝ :=
  F (X T) - F (X 0) -
    dyadicMultidimensionalItoApproximationUpTo F X T n -
    dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n

/-- Summing the one-step Taylor expansions of `F` along the dyadic row
recovers the endpoint increment `F (X T) - F (X 0)`. -/
theorem dyadicMultidimensionalItoTaylorDecomposition_eq
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (_hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    F (X T) - F (X 0) =
      dyadicMultidimensionalItoApproximationUpTo F X T n +
        dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n +
        partitionPathwiseMultidimensionalItoTaylorRemainder F X T n := by
  rw [partitionPathwiseMultidimensionalItoTaylorRemainder]
  ring

/-- Every Hessian entry has small oscillation on all dyadic line
segments once the dyadic mesh is sufficiently fine. -/
private theorem eventually_secondPartialOscillation_on_dyadicSegments
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (T : NNReal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ i j : Fin d,
        ∀ k ∈ Finset.range (partitionBoundIndex dyadicPartitionSequence n T),
          ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            ∀ v ∈ Set.uIcc (0 : ℝ) 1,
              |(secondPartialDeriv F i j)
                    (X (dyadicPartitionSequence n k) +
                      u • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                        X (dyadicPartitionSequence n k))) -
                  (secondPartialDeriv F i j)
                    (X (dyadicPartitionSequence n k) +
                      v • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                        X (dyadicPartitionSequence n k)))| ≤
                2 * ε := by
  classical
  have hpair :
      ∀ i j : Fin d,
        ∀ᶠ n in atTop,
          ∀ k ∈ Finset.range (partitionBoundIndex dyadicPartitionSequence n T),
            ∀ u ∈ Set.uIcc (0 : ℝ) 1,
              ∀ v ∈ Set.uIcc (0 : ℝ) 1,
                |(secondPartialDeriv F i j)
                      (X (dyadicPartitionSequence n k) +
                        u • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                          X (dyadicPartitionSequence n k))) -
                    (secondPartialDeriv F i j)
                      (X (dyadicPartitionSequence n k) +
                        v • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                          X (dyadicPartitionSequence n k)))| ≤
                  2 * ε := by
    intro i j
    obtain ⟨C, hC⟩ :
        ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : NNReal) T, ‖X t‖ ≤ C :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).exists_bound_of_continuousOn
        X.continuous.continuousOn
    have hC_nonneg : 0 ≤ C := by
      have h0norm : 0 ≤ ‖X 0‖ := norm_nonneg (X 0)
      exact le_trans h0norm (hC 0 (by simp))
    have hSecondUC :
        UniformContinuousOn (secondPartialDeriv F i j) (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) C) := by
      -- Proof comment: the Hessian entry is uniformly continuous on the compact ball that
      -- contains every dyadic line segment of the path.
      exact
        (ProperSpace.isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin d))) C).uniformContinuousOn_of_continuous
          ((continuous_secondPartialDeriv F hf i j).continuousOn)
    have hXPathUC : UniformContinuousOn X (Set.Icc (0 : NNReal) T) := by
      -- Proof comment: the path itself is uniformly continuous on the compact time interval.
      exact isCompact_Icc.uniformContinuousOn_of_continuous X.continuous.continuousOn
    rcases (Metric.uniformContinuousOn_iff_le.mp hSecondUC) (2 * ε) (by linarith) with
      ⟨δ, hδ_pos, hδ_spec⟩
    rcases (Metric.uniformContinuousOn_iff_le.mp hXPathUC) δ hδ_pos with
      ⟨η, hη_pos, hη_spec⟩
    have hmesh :
        ∀ᶠ n in atTop, partitionMesh dyadicPartitionSequence n ≤ ENNReal.ofReal η := by
      -- Proof comment: eventual mesh control converts the time modulus into a spatial modulus
      -- for each dyadic interval.
      exact
        (ENNReal.tendsto_nhds_zero.1
          (IsAdmissiblePartitionSequence.mesh_tendsto_zero (P := dyadicPartitionSequence)))
          (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)
    filter_upwards [hmesh] with n hn k hk u hu v hv
    have hk_lt : k < partitionBoundIndex dyadicPartitionSequence n T := Finset.mem_range.mp hk
    have hleftTime :
        dyadicPartitionSequence n k ∈ Set.Icc (0 : NNReal) T :=
      partitionPoint_mem_Icc_of_lt_truncationBoundIndex dyadicPartitionSequence n k T hk_lt
    have hrightTime :
        partitionNextPointUpTo dyadicPartitionSequence n k T ∈ Set.Icc (0 : NNReal) T :=
      partitionNextPointUpTo_mem_Icc_of_lt_partitionBoundIndex
        dyadicPartitionSequence n k T hk_lt
    have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hu
    have hvIcc : v ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hv
    let x : (EuclideanSpace ℝ (Fin d)) := X (dyadicPartitionSequence n k)
    let y : (EuclideanSpace ℝ (Fin d)) := X (partitionNextPointUpTo dyadicPartitionSequence n k T)
    have hx_norm : ‖x‖ ≤ C := by
      exact hC _ hleftTime
    have hy_norm : ‖y‖ ≤ C := by
      exact hC _ hrightTime
    have htime :
        dist (dyadicPartitionSequence n k) (partitionNextPointUpTo dyadicPartitionSequence n k T) ≤
          η := by
      have hedist :
          edist
              (dyadicPartitionSequence n k)
              (partitionNextPointUpTo dyadicPartitionSequence n k T) ≤
            ENNReal.ofReal η := by
        exact
          (edist_partitionPoint_partitionNextPointUpTo_le_truncationMesh
            dyadicPartitionSequence n k T hk_lt).trans hn
      exact (edist_le_ofReal (le_of_lt hη_pos)).1 hedist
    have hendpoint : dist x y ≤ δ := by
      -- Proof comment: small mesh makes the dyadic endpoint values close in the state space.
      exact hη_spec _ hleftTime _ hrightTime htime
    have hsegment_mem :
        ∀ w ∈ Set.Icc (0 : ℝ) 1, x + w • (y - x) ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) C := by
      intro w hw
      have hw0 : 0 ≤ w := hw.1
      have hw1 : w ≤ 1 := hw.2
      have hrewrite : x + w • (y - x) = (1 - w) • x + w • y := by
        ext m
        simp [x, y]
        ring
      have hnorm :
          ‖x + w • (y - x)‖ ≤ C := by
        calc
          ‖x + w • (y - x)‖ = ‖(1 - w) • x + w • y‖ := by
            rw [hrewrite]
          _ ≤ ‖(1 - w) • x‖ + ‖w • y‖ := norm_add_le _ _
          _ = |1 - w| * ‖x‖ + |w| * ‖y‖ := by
            rw [norm_smul, norm_smul]
            simp only [Real.norm_eq_abs]
          _ ≤ (1 - w) * C + w * C := by
            have hw1' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
            rw [abs_of_nonneg hw1', abs_of_nonneg hw0]
            gcongr
          _ = C := by
            ring
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
    have huv : |u - v| ≤ 1 := by
      refine abs_le.mpr ?_
      constructor
      · linarith [huIcc.1, hvIcc.2]
      · linarith [huIcc.2, hvIcc.1]
    have hdist :
        dist (x + u • (y - x)) (x + v • (y - x)) ≤ δ := by
      calc
        dist (x + u • (y - x)) (x + v • (y - x))
            = ‖(u - v) • (y - x)‖ := by
                rw [dist_eq_norm]
                congr 1
                ext m
                simp [x, y]
                ring
        _ = |u - v| * ‖y - x‖ := by
              rw [norm_smul]
              simp only [Real.norm_eq_abs]
        _ ≤ 1 * ‖y - x‖ := by
              gcongr
        _ = dist x y := by
              rw [dist_eq_norm, norm_sub_rev]
              simp
        _ ≤ δ := hendpoint
    -- Proof comment: both segment points stay in the compact ball, and their distance is
    -- controlled by the endpoint distance of the dyadic interval.
    simpa [x, y, Real.dist_eq] using
      hδ_spec
        (x + u • (y - x))
        (hsegment_mem _ huIcc)
        (x + v • (y - x))
        (hsegment_mem _ hvIcc)
        hdist
  choose N hN using fun ij : Fin d × Fin d ↦ Filter.eventually_atTop.1 (hpair ij.1 ij.2)
  let Nmax : ℕ := Finset.univ.sup N
  -- Proof comment: finitely many coordinate pairs are involved, so one common row index works
  -- for all Hessian entries simultaneously.
  refine Filter.eventually_atTop.2 ⟨Nmax, ?_⟩
  intro n hn i j
  exact hN (i, j) n (le_trans (Finset.le_sup (Finset.mem_univ (i, j))) hn)

/-- A uniformly bounded coefficient matrix contributes at most `d`
times the diagonal square mass when paired with one increment vector. -/
private theorem abs_sum_mul_mul_le_card_mul_sum_sq
    {ε : ℝ} (hε : 0 ≤ ε)
    (A : Fin d → Fin d → ℝ) (δ : Fin d → ℝ)
    (hA : ∀ i j : Fin d, |A i j| ≤ ε) :
    |∑ i : Fin d, ∑ j : Fin d, A i j * δ i * δ j| ≤
      ε * (d : ℝ) * ∑ i : Fin d, (δ i)^2 := by
  have habs :
      |∑ i : Fin d, ∑ j : Fin d, A i j * δ i * δ j| ≤
        ∑ i : Fin d, ∑ j : Fin d, |A i j * δ i * δ j| := by
    calc
      |∑ i : Fin d, ∑ j : Fin d, A i j * δ i * δ j|
          ≤ ∑ i : Fin d, |∑ j : Fin d, A i j * δ i * δ j| := by
            simpa using
              (Finset.abs_sum_le_sum_abs
                (fun i : Fin d ↦ ∑ j : Fin d, A i j * δ i * δ j)
                (Finset.univ : Finset (Fin d)))
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * δ i * δ j| := by
            refine Finset.sum_le_sum ?_
            intro i hi
            simpa using
              (Finset.abs_sum_le_sum_abs
                (fun j : Fin d ↦ A i j * δ i * δ j)
                (Finset.univ : Finset (Fin d)))
  have hcoeff :
      ∑ i : Fin d, ∑ j : Fin d, |A i j * δ i * δ j| ≤
        ∑ i : Fin d, ∑ j : Fin d, ε * |δ i| * |δ j| := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hδ_nonneg : 0 ≤ |δ i| * |δ j| := by positivity
    have hmul :
        |A i j| * (|δ i| * |δ j|) ≤ ε * (|δ i| * |δ j|) :=
      mul_le_mul_of_nonneg_right (hA i j) hδ_nonneg
    simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hsum_sq :
      (∑ i : Fin d, |δ i|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (δ i)^2 := by
    simpa [sq_abs] using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin d)))
        (f := fun i : Fin d ↦ |δ i|))
  have hεsum_sq :
      ε * (∑ i : Fin d, |δ i|) ^ 2 ≤ ε * ((d : ℝ) * ∑ i : Fin d, (δ i)^2) :=
    mul_le_mul_of_nonneg_left hsum_sq hε
  calc
    |∑ i : Fin d, ∑ j : Fin d, A i j * δ i * δ j|
        ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * δ i * δ j| := habs
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ε * |δ i| * |δ j| := hcoeff
    _ = ε * (∑ i : Fin d, |δ i|) ^ 2 := by
      calc
        ∑ i : Fin d, ∑ j : Fin d, ε * |δ i| * |δ j|
            = ∑ i : Fin d, (ε * |δ i|) * ∑ j : Fin d, |δ j| := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                rw [Finset.mul_sum]
        _ = (∑ i : Fin d, ε * |δ i|) * ∑ j : Fin d, |δ j| := by
              rw [← Finset.sum_mul]
        _ = ε * (∑ i : Fin d, |δ i|) * ∑ j : Fin d, |δ j| := by
              rw [← Finset.mul_sum]
        _ = ε * (∑ i : Fin d, |δ i|) ^ 2 := by
              ring
    _ ≤ ε * ((d : ℝ) * ∑ i : Fin d, (δ i)^2) := hεsum_sq
    _ = ε * (d : ℝ) * ∑ i : Fin d, (δ i)^2 := by ring

/-- The algebraic remainder is the sum of the cellwise Taylor errors
along the clipped dyadic row. -/
private theorem partitionPathwiseMultidimensionalItoTaylorRemainder_eq_sum_cellwiseError
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    partitionPathwiseMultidimensionalItoTaylorRemainder F X T n =
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
        F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
          F (X (dyadicPartitionSequence n k)) -
          (∑ i : Fin d,
            (coordinatePartialDeriv F i) (X (dyadicPartitionSequence n k)) *
              (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
                X (dyadicPartitionSequence n k) i)) -
          (1 / 2 : ℝ) *
            ∑ i : Fin d, ∑ j : Fin d,
              (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) *
                (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
                  X (dyadicPartitionSequence n k) i) *
                (X (partitionNextPointUpTo dyadicPartitionSequence n k T) j -
                  X (dyadicPartitionSequence n k) j) := by
  let FX : C(NNReal, ℝ) :=
    ⟨fun t ↦ F (X t), hf.continuous.comp X.continuous⟩
  have htel :
      F (X T) - F (X 0) =
        Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
          F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
            F (X (dyadicPartitionSequence n k)) := by
    simpa [FX] using
      (partitionIncrementSum_eq_endpointIncrement FX dyadicPartitionSequence T n).symm
  -- Proof comment: rewrite the endpoint increment as the telescoping sum of cell increments and
  -- subtract the first- and second-order dyadic sums termwise.
  rw [partitionPathwiseMultidimensionalItoTaylorRemainder,
    dyadicMultidimensionalItoApproximationUpTo_def,
    dyadicMultidimensionalItoCorrectionApproximationUpTo_def,
    htel, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]

/-- One dyadic cell is controlled by the scalar left-point Taylor
estimate applied to the line `u ↦ F (x + u • δ)`. -/
private theorem abs_cellwiseLineTaylorError_le
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (T : NNReal) (n k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (_hk : k ∈ Finset.range (partitionBoundIndex dyadicPartitionSequence n T))
    (hosc :
      ∀ i j : Fin d,
        ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          ∀ v ∈ Set.uIcc (0 : ℝ) 1,
            |(secondPartialDeriv F i j)
                  (X (dyadicPartitionSequence n k) +
                    u • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                      X (dyadicPartitionSequence n k))) -
                (secondPartialDeriv F i j)
                  (X (dyadicPartitionSequence n k) +
                    v • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                      X (dyadicPartitionSequence n k)))| ≤
              2 * ε) :
    |F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
        F (X (dyadicPartitionSequence n k)) -
        (∑ i : Fin d,
          (coordinatePartialDeriv F i) (X (dyadicPartitionSequence n k)) *
            (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
              X (dyadicPartitionSequence n k) i)) -
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d,
            (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) *
              (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
                X (dyadicPartitionSequence n k) i) *
              (X (partitionNextPointUpTo dyadicPartitionSequence n k T) j -
                X (dyadicPartitionSequence n k) j)| ≤
      (2 * ε) * (d : ℝ) *
        ∑ i : Fin d,
          (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
            X (dyadicPartitionSequence n k) i) ^ 2 := by
  let x : (EuclideanSpace ℝ (Fin d)) := X (dyadicPartitionSequence n k)
  let y : (EuclideanSpace ℝ (Fin d)) := X (partitionNextPointUpTo dyadicPartitionSequence n k T)
  let δ : (EuclideanSpace ℝ (Fin d)) := y - x
  let g : ℝ → ℝ := fun u ↦ F (x + u • δ)
  let η : ℝ := (2 * ε) * (d : ℝ) * ∑ i : Fin d, (δ i)^2
  have hg : ContDiff ℝ 2 g := by
    -- Proof comment: restricting a `C²` map to an affine line preserves `C²` regularity.
    fun_prop
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, (δ i)^2 := by
    exact Finset.sum_nonneg fun i hi ↦ sq_nonneg (δ i)
  have hη_nonneg : 0 ≤ η := by
    positivity
  have hlineOsc :
      ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        |iteratedDeriv 2 g u - iteratedDeriv 2 g v| ≤ η := by
    intro u hu v hv
    let A : Fin d → Fin d → ℝ := fun i j ↦
      (secondPartialDeriv F i j) (x + u • δ) - (secondPartialDeriv F i j) (x + v • δ)
    have hA : ∀ i j : Fin d, |A i j| ≤ 2 * ε := by
      intro i j
      simpa [A, x, δ] using hosc i j u hu v hv
    calc
      |iteratedDeriv 2 g u - iteratedDeriv 2 g v|
          = |∑ i : Fin d, ∑ j : Fin d, A i j * δ i * δ j| := by
              rw [lineSecondDeriv_eq_sum_secondPartialDeriv_mul_mul F hf x δ u,
                lineSecondDeriv_eq_sum_secondPartialDeriv_mul_mul F hf x δ v]
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [A]
              ring
      _ ≤ (2 * ε) * (d : ℝ) * ∑ i : Fin d, (δ i)^2 := by
            exact
              abs_sum_mul_mul_le_card_mul_sum_sq
                (d := d) (ε := 2 * ε) (show 0 ≤ 2 * ε by nlinarith) A δ hA
      _ = η := by rfl
  have hTaylor :
      |g 1 - g 0 - deriv g 0 * (1 - 0) -
          ((1 : ℝ) / 2) * iteratedDeriv 2 g 0 * (1 - 0) ^ 2| ≤
        η * (1 - 0) ^ 2 := by
    exact leftpointTaylorIncrementError_le g hg (a := 0) (b := 1) (ε := η) (by norm_num)
      hη_nonneg hlineOsc
  have hderiv0 :
      deriv g 0 = ∑ i : Fin d, (coordinatePartialDeriv F i) x * δ i := by
    simpa [g] using
      lineDeriv_eq_sum_partialDeriv_mul F (hf.differentiable (by norm_num)) x δ 0
  have hsecond0 :
      iteratedDeriv 2 g 0 = ∑ i : Fin d, ∑ j : Fin d, (secondPartialDeriv F i j) x * δ i * δ j := by
    simpa [g] using lineSecondDeriv_eq_sum_secondPartialDeriv_mul_mul F hf x δ 0
  have hzero : x + (0 : ℝ) • δ = x := by simp
  have hone : x + (1 : ℝ) • δ = y := by
    ext i
    simp [δ, x, y]
  -- Proof comment: rewrite the scalar line estimate back into the endpoint, gradient, and Hessian
  -- data of the current dyadic cell.
  rw [hderiv0, hsecond0] at hTaylor
  simpa [g, x, y, δ, η, hzero, hone] using hTaylor

/-- If every Hessian entry has small oscillation on every contributing
dyadic line segment, then the full rowwise Taylor remainder is controlled by the coordinate square
masses. -/
theorem abs_partitionPathwiseMultidimensionalItoTaylorRemainder_le
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d) (T : NNReal) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hosc :
      ∀ i j : Fin d,
        ∀ k ∈ Finset.range (partitionBoundIndex dyadicPartitionSequence n T),
          ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            ∀ v ∈ Set.uIcc (0 : ℝ) 1,
              |(secondPartialDeriv F i j)
                    (X (dyadicPartitionSequence n k) +
                      u • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                        X (dyadicPartitionSequence n k))) -
                  (secondPartialDeriv F i j)
                    (X (dyadicPartitionSequence n k) +
                      v • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                        X (dyadicPartitionSequence n k)))| ≤
                2 * ε) :
    |partitionPathwiseMultidimensionalItoTaylorRemainder F X T n| ≤
      (2 * ε) * (d : ℝ) *
        ∑ i : Fin d,
          weightedPartitionSquareVariationSum
            (fun _ ↦ (1 : ℝ))
            (vectorPathComponent X i)
            dyadicPartitionSequence
            T
            n := by
  let N := partitionBoundIndex dyadicPartitionSequence n T
  let inc : ℕ → Fin d → ℝ := fun k i ↦
    X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
      X (dyadicPartitionSequence n k) i
  -- Proof comment: bound the absolute value of the rowwise error by the sum of the cellwise
  -- errors and then commute the cell and coordinate sums to recover the diagonal quadratic masses.
  calc
    |partitionPathwiseMultidimensionalItoTaylorRemainder F X T n|
        = |Finset.sum (Finset.range N) (fun k ↦
            F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
              F (X (dyadicPartitionSequence n k)) -
              (∑ i : Fin d,
                (coordinatePartialDeriv F i) (X (dyadicPartitionSequence n k)) * inc k i) -
              (1 / 2 : ℝ) *
                ∑ i : Fin d, ∑ j : Fin d,
                  (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) * inc k i * inc k j)| := by
            simpa [N, inc] using
              congrArg abs
                (partitionPathwiseMultidimensionalItoTaylorRemainder_eq_sum_cellwiseError
                  F hf X T n)
    _ ≤ Finset.sum (Finset.range N) (fun k ↦
          |F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
              F (X (dyadicPartitionSequence n k)) -
              (∑ i : Fin d,
                (coordinatePartialDeriv F i) (X (dyadicPartitionSequence n k)) * inc k i) -
              (1 / 2 : ℝ) *
                ∑ i : Fin d, ∑ j : Fin d,
                  (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) * inc k i * inc k j|) := by
            simpa using
              (Finset.abs_sum_le_sum_abs
                (fun k : ℕ ↦
                  F (X (partitionNextPointUpTo dyadicPartitionSequence n k T)) -
                    F (X (dyadicPartitionSequence n k)) -
                    (∑ i : Fin d,
                      (coordinatePartialDeriv F i) (X (dyadicPartitionSequence n k)) * inc k i) -
                    (1 / 2 : ℝ) *
                      ∑ i : Fin d, ∑ j : Fin d,
                        (secondPartialDeriv F i j) (X (dyadicPartitionSequence n k)) * inc k i * inc k j)
                (Finset.range N))
    _ ≤ Finset.sum (Finset.range N) (fun k ↦
          (2 * ε) * (d : ℝ) * ∑ i : Fin d, (inc k i)^2) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            simpa [inc] using
              abs_cellwiseLineTaylorError_le F hf X T n k hε hk
                (fun i j u hu v hv ↦ hosc i j k (by simpa [N] using hk) u hu v hv)
    _ = (2 * ε) * (d : ℝ) * ∑ i : Fin d,
          weightedPartitionSquareVariationSum
            (fun _ ↦ (1 : ℝ))
            (vectorPathComponent X i)
            dyadicPartitionSequence
            T
            n := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [weightedPartitionSquareVariationSum_def]
            refine Finset.sum_congr rfl ?_
            intro k hk
            simp [inc]

/-- The dyadic Taylor remainder at the fixed horizon `T` tends to `0`
once the one-step Taylor expansion is summed over the dyadic row and compared with the quadratic
correction sequence. -/
theorem tendsto_dyadicMultidimensionalItoTaylorRemainder
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d)
    (hX : X ∈ ContinuousQuadraticCovariationClass d) (T : NNReal) :
    Tendsto
      (fun n ↦
        F (X T) - F (X 0) -
          dyadicMultidimensionalItoApproximationUpTo F X T n -
          dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
      atTop
      (nhds 0) := by
  rcases (mem_𝒞_qv_d_iff_exists_family X).mp hX with ⟨cov, hcov⟩
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let M : ℝ := ∑ i : Fin d, (|cov i i T| + 1)
  let B : ℝ := (d : ℝ) * M + 1
  let η : ℝ := ε / (2 * B)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    refine Finset.sum_nonneg ?_
    intro i hi
    positivity
  have hB_pos : 0 < B := by
    dsimp [B]
    nlinarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hε (by positivity)
  have hη_nonneg : 0 ≤ η := hη_pos.le
  have hOsc :
      ∀ᶠ n in atTop,
        ∀ i j : Fin d,
          ∀ k ∈ Finset.range (partitionBoundIndex dyadicPartitionSequence n T),
            ∀ u ∈ Set.uIcc (0 : ℝ) 1,
              ∀ v ∈ Set.uIcc (0 : ℝ) 1,
                |(secondPartialDeriv F i j)
                      (X (dyadicPartitionSequence n k) +
                        u • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                          X (dyadicPartitionSequence n k))) -
                    (secondPartialDeriv F i j)
                      (X (dyadicPartitionSequence n k) +
                        v • (X (partitionNextPointUpTo dyadicPartitionSequence n k T) -
                          X (dyadicPartitionSequence n k)))| ≤
                  2 * η :=
    eventually_secondPartialOscillation_on_dyadicSegments F hf X T hη_pos
  have hmass_i :
      ∀ i : Fin d,
        ∀ᶠ n in atTop,
          weightedPartitionSquareVariationSum
              (fun _ ↦ (1 : ℝ))
              (vectorPathComponent X i)
              dyadicPartitionSequence
              T
              n ≤
            |cov i i T| + 1 := by
    intro i
    have hsq : HasSquareVariationAlong (vectorPathComponent X i) (cov i i) :=
      hasSquareVariationAlong_of_hasQuadraticCovariationAlong_self (hcov i i)
    simpa [weightedPartitionSquareVariationSum_def,
      weightedDyadicSquareVariationSum, vectorPathComponent_apply] using
      eventually_le_weightedDyadicSquareVariationSum_one_abs_add_one hsq T
  have hmassAll :
      ∀ᶠ n in atTop,
        ∀ i : Fin d,
          weightedPartitionSquareVariationSum
              (fun _ ↦ (1 : ℝ))
              (vectorPathComponent X i)
              dyadicPartitionSequence
              T
              n ≤
            |cov i i T| + 1 := by
    choose N hN using fun i : Fin d ↦ Filter.eventually_atTop.1 (hmass_i i)
    let Nmax : ℕ := Finset.univ.sup N
    refine Filter.eventually_atTop.2 ⟨Nmax, ?_⟩
    intro n hn i
    exact hN i n (le_trans (Finset.le_sup (Finset.mem_univ i)) hn)
  have hmass :
      ∀ᶠ n in atTop,
        ∑ i : Fin d,
          weightedPartitionSquareVariationSum
            (fun _ ↦ (1 : ℝ))
            (vectorPathComponent X i)
            dyadicPartitionSequence
            T
            n ≤
          M := by
    filter_upwards [hmassAll] with n hn
    dsimp [M]
    exact Finset.sum_le_sum fun i hi ↦ hn i
  have hdMB : (d : ℝ) * M < B := by
    dsimp [B]
    linarith
  have hstrict :
      (2 * η) * (d : ℝ) * M < ε := by
    have hratio : ((d : ℝ) * M) / B < 1 := by
      exact (div_lt_one hB_pos).2 hdMB
    have hmul : ε * (((d : ℝ) * M) / B) < ε := by
      simpa using mul_lt_mul_of_pos_left hratio hε
    simpa [η, B, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hmul
  have hfactor_nonneg : 0 ≤ (2 * η) * (d : ℝ) := by positivity
  have hfinal :
      ∀ᶠ n in atTop,
        dist
          (F (X T) - F (X 0) -
            dyadicMultidimensionalItoApproximationUpTo F X T n -
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
          0 < ε := by
    filter_upwards [hOsc, hmass] with n hnOsc hnMass
    have hbound :=
      abs_partitionPathwiseMultidimensionalItoTaylorRemainder_le F hf X T n hη_nonneg hnOsc
    have hscaled :
        (2 * η) * (d : ℝ) *
            ∑ i : Fin d,
              weightedPartitionSquareVariationSum
                (fun _ ↦ (1 : ℝ))
                (vectorPathComponent X i)
                dyadicPartitionSequence
                T
                n ≤
          (2 * η) * (d : ℝ) * M :=
      mul_le_mul_of_nonneg_left hnMass hfactor_nonneg
    have hlt :
        |F (X T) - F (X 0) -
            dyadicMultidimensionalItoApproximationUpTo F X T n -
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n| < ε :=
      lt_of_le_of_lt hbound (lt_of_le_of_lt hscaled hstrict)
    simpa [Real.dist_eq] using hlt
  simpa using hfinal

/-- The dyadic left-point sums defining the multidimensional pathwise Itô integral converge on
`[0,T]` for any path in `𝒞_qv^d`. -/
theorem tendsto_dyadicMultidimensionalItoApproximationUpTo
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d)
    (hX : X ∈ ContinuousQuadraticCovariationClass d) (T : NNReal) :
    Tendsto
      (fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n)
      atTop
      (nhds (pathwiseMultidimensionalItoIntegral F X T)) := by
  let L : ℝ := F (X T) - F (X 0) - pathwiseMultidimensionalItoCorrection F X T
  have hR :
      Tendsto
        (fun n ↦
          F (X T) - F (X 0) -
            dyadicMultidimensionalItoApproximationUpTo F X T n -
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
        atTop
        (nhds 0) :=
    tendsto_dyadicMultidimensionalItoTaylorRemainder F hf X hX T
  have hCorr :
      Tendsto
        (fun n ↦ dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
        atTop
        (nhds (pathwiseMultidimensionalItoCorrection F X T)) :=
    pathwiseMultidimensionalItoCorrection_spec F hf X hX T
  have hsum :
      Tendsto
        (fun n ↦
          (F (X T) - F (X 0) -
              dyadicMultidimensionalItoApproximationUpTo F X T n -
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
        atTop
        (nhds (pathwiseMultidimensionalItoCorrection F X T)) := by
    -- Proof comment: the Taylor remainder tends to `0`, so adding back the convergent correction
    -- leaves exactly the correction limit.
    simpa using hR.add hCorr
  have hlim :
      Tendsto
        (fun n ↦
          F (X T) - F (X 0) -
            ((F (X T) - F (X 0) -
                dyadicMultidimensionalItoApproximationUpTo F X T n -
                dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n))
        atTop
        (nhds L) := by
    -- Proof comment: subtract the convergent correction-plus-remainder block from the fixed
    -- endpoint increment to isolate the first-order dyadic integral sum.
    have hconst :
        Tendsto (fun _ : ℕ ↦ F (X T) - F (X 0)) atTop (nhds (F (X T) - F (X 0))) :=
      tendsto_const_nhds
    simpa [L] using hconst.sub hsum
  have hrewrite :
      (fun n ↦
        F (X T) - F (X 0) -
          ((F (X T) - F (X 0) -
              dyadicMultidimensionalItoApproximationUpTo F X T n -
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)) =
        fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n := by
    funext n
    ring
  have hlim' :
      Tendsto (fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n) atTop (nhds L) := by
    simpa [hrewrite] using hlim
  have hcanon :
      pathwiseMultidimensionalItoIntegral F X T = L :=
    pathwiseMultidimensionalItoIntegral_eq_of_tendsto F X T hlim'
  -- Proof comment: rewrite the concrete limit through the canonical `limUnder` definition of the
  -- multidimensional pathwise Itô integral.
  simpa [hcanon] using hlim

/-- If `X ∈ 𝒞_qv^d` and `F ∈ C²(ℝ^d)`, then the pathwise multidimensional Itô formula holds with
the named quadratic-covariation correction term `pathwiseMultidimensionalItoCorrection F X T`. -/
theorem pathwiseMultidimensionalItoFormula_eq_canonicalCorrection
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d)
    (hX : X ∈ ContinuousQuadraticCovariationClass d)
    (T : NNReal) :
    F (X T) - F (X 0) =
      pathwiseMultidimensionalItoIntegral F X T +
        pathwiseMultidimensionalItoCorrection F X T := by
  have hR :
      Tendsto
        (fun n ↦
          F (X T) - F (X 0) -
            dyadicMultidimensionalItoApproximationUpTo F X T n -
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
        atTop
        (nhds 0) :=
    tendsto_dyadicMultidimensionalItoTaylorRemainder F hf X hX T
  have hIto :
      Tendsto
        (fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n)
        atTop
        (nhds (pathwiseMultidimensionalItoIntegral F X T)) :=
    tendsto_dyadicMultidimensionalItoApproximationUpTo F hf X hX T
  have hCorr :
      Tendsto
        (fun n ↦ dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)
        atTop
        (nhds (pathwiseMultidimensionalItoCorrection F X T)) :=
    pathwiseMultidimensionalItoCorrection_spec F hf X hX T
  have hsum :
      Tendsto
        (fun n ↦
          (F (X T) - F (X 0) -
              dyadicMultidimensionalItoApproximationUpTo F X T n -
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
            (dyadicMultidimensionalItoApproximationUpTo F X T n +
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n))
        atTop
        (nhds
          (pathwiseMultidimensionalItoIntegral F X T +
            pathwiseMultidimensionalItoCorrection F X T)) := by
    -- Proof comment: add the vanishing Taylor remainder back to the convergent first- and
    -- second-order dyadic sums.
    simpa [add_assoc] using hR.add (hIto.add hCorr)
  have hconst :
      (fun n ↦
        (F (X T) - F (X 0) -
            dyadicMultidimensionalItoApproximationUpTo F X T n -
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
          (dyadicMultidimensionalItoApproximationUpTo F X T n +
            dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n)) =
        fun _ ↦ F (X T) - F (X 0) := by
    funext n
    ring
  have hconstT :
      Tendsto
        (fun n ↦
          (F (X T) - F (X 0) -
              dyadicMultidimensionalItoApproximationUpTo F X T n -
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n) +
            (dyadicMultidimensionalItoApproximationUpTo F X T n +
              dyadicMultidimensionalItoCorrectionApproximationUpTo F X T n))
        atTop
        (nhds (F (X T) - F (X 0))) := by
    rw [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hconstT hsum

/-- If `X ∈ 𝒞_qv^d` and `F ∈ C²(ℝ^d)`, then
`F (X_T) - F (X_0) = ∫_0^T ∇ F(X_s) dX_s +
  (1 / 2) ∑_{i,j} ∫_0^T ∂ᵢ∂ⱼ F(X_s) d⟨Xⁱ, Xʲ⟩_s`,
where the last term is expressed by the canonical dyadic pathwise quadratic-covariation
integrals. -/
theorem pathwiseMultidimensionalItoFormula
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d)
    (hX : X ∈ ContinuousQuadraticCovariationClass d)
    (T : NNReal) :
    F (X T) - F (X 0) =
      pathwiseMultidimensionalItoIntegral F X T +
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d,
              pathwiseQuadraticCovariationIntegral
                (fun s ↦ (secondPartialDeriv F i j) (X s))
                (vectorPathComponent X i)
                (vectorPathComponent X j)
                T := by
  simpa [pathwiseMultidimensionalItoCorrection] using
    pathwiseMultidimensionalItoFormula_eq_canonicalCorrection F hf X hX T

end ProbabilityTheory.PathwiseIto
