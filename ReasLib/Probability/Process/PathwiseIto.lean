/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartitionSum
public import ReasLib.Probability.Process.PathVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar pathwise Itô calculus

Left-point sums along an admissible partition sequence define the
totalized scalar pathwise Itô integral. For a twice continuously
differentiable function of the path, the module writes the change in
its value as the integral of its first derivative plus the residual
defined by their difference.

The dyadic product rule identifies the change in the product of two
paths as the sum of the two cross-integrals and their quadratic
covariation, assuming the left-point sums converge. Continuous
quadratic variations of the sum and difference paths give the
covariation by polarization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

/-- The left-point partition sum `∑ H_t (X_{t'} - X_t)` on `[0, T]` along the `n`-th row of an
admissible partition sequence `P`. -/
def partitionPathwiseItoApproximationUpTo
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) : ℝ :=
  _root_.ProbabilityTheory.PathwiseIto.leftPartitionSum H X P T n

/-- `HasPathwiseItoIntegralAlong H X P I` means that the left-point partition sums of `H` against
`X` along the admissible partition sequence `P` converge pointwise to the chosen realization `I`.
-/
def HasPathwiseItoIntegralAlong
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (I : NNReal → ℝ) : Prop :=
  ∀ T : NNReal,
    Tendsto (partitionPathwiseItoApproximationUpTo H X P T) atTop (nhds (I T))

/-- A pathwise Itô integral realization yields the defining convergence statement at each fixed
time horizon. -/
theorem HasPathwiseItoIntegralAlong.tendsto
    {H : NNReal → ℝ} {X : ContinuousMap NNReal ℝ} {P : ℕ → ℕ → NNReal}
    [IsAdmissiblePartitionSequence P] {I : NNReal → ℝ}
    (hI : HasPathwiseItoIntegralAlong H X P I) (T : NNReal) :
    Tendsto (partitionPathwiseItoApproximationUpTo H X P T) atTop (nhds (I T)) :=
  hI T

/-- The totalized pathwise Itô integral of `H` against `X` along the admissible partition
sequence `P` is the pointwise `limUnder` of the left-point partition sums. -/
noncomputable def pathwiseItoIntegralAlong
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] :
    NNReal → ℝ :=
  fun T ↦ limUnder atTop (partitionPathwiseItoApproximationUpTo H X P T)

/-- If the left-point partition sums converge pointwise to `I`, the totalized pathwise Itô
integral agrees with `I` as a function of the horizon. -/
theorem HasPathwiseItoIntegralAlong.eq_pathwiseItoIntegralAlong
    {H : NNReal → ℝ} {X : ContinuousMap NNReal ℝ} {P : ℕ → ℕ → NNReal}
    [IsAdmissiblePartitionSequence P]
    {I : NNReal → ℝ}
    (hI : HasPathwiseItoIntegralAlong H X P I) :
    pathwiseItoIntegralAlong H X P = I := by
  ext T
  simpa [pathwiseItoIntegralAlong] using (hI T).limUnder_eq

/-- If the left-point partition sums converge to `L` at horizon `T`, the totalized pathwise Itô
integral at `T` equals `L`. -/
theorem pathwiseItoIntegralAlong_eq_of_tendsto
    {H : NNReal → ℝ} {X : ContinuousMap NNReal ℝ} {P : ℕ → ℕ → NNReal}
    [IsAdmissiblePartitionSequence P]
    {L : ℝ} (T : NNReal)
    (hlim : Tendsto (partitionPathwiseItoApproximationUpTo H X P T) atTop (nhds L)) :
    pathwiseItoIntegralAlong H X P T = L := by
  rw [pathwiseItoIntegralAlong, hlim.limUnder_eq]

/-- The correction residual is the endpoint increment of `F ∘ X` on `[0, T]` minus the
totalized pathwise Itô integral of `F′(X)` along the admissible partition sequence `P`. -/
noncomputable def pathwiseItoCorrectionAlong
    (F : ℝ → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] :
    NNReal → ℝ :=
  fun T ↦
    F (X T) - F (X 0) -
      pathwiseItoIntegralAlong (fun t ↦ deriv F (X t)) X P T

/-- Evaluating `pathwiseItoCorrectionAlong F X P` rewrites it as the endpoint increment of `F ∘ X`
minus the totalized Itô integral of `F′(X)`. -/
theorem pathwiseItoCorrectionAlong_def
    (F : ℝ → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) :
    pathwiseItoCorrectionAlong F X P T =
      F (X T) - F (X 0) -
        pathwiseItoIntegralAlong (fun t ↦ deriv F (X t)) X P T := rfl

/-- For a `C²` function `F` and a path `X` with continuous square variation along the
admissible partition sequence `P`, the endpoint increment of `F ∘ X` on `[0, T]` is the
totalized pathwise Itô integral of `F′(X)` plus the correction residual. -/
theorem pathwiseItoFormula
    (F : ℝ → ℝ) (hf : ContDiff ℝ 2 F)
    (X : ContinuousMap NNReal ℝ)
    (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P)
    (T : NNReal) :
    F (X T) - F (X 0) =
      pathwiseItoIntegralAlong (fun t ↦ deriv F (X t)) X P T +
        pathwiseItoCorrectionAlong F X P T := by
  rw [pathwiseItoCorrectionAlong_def]
  rw [add_comm]
  exact Eq.symm <|
    sub_add_cancel
      (F (X T) - F (X 0))
      (pathwiseItoIntegralAlong (fun t ↦ deriv F (X t)) X P T)

/-- For a `C²` function `F` and a path `X ∈ 𝒞_qvAlong P`, the endpoint increment of
`F ∘ X` is the totalized pathwise Itô integral of `F′(X)` plus the correction residual. -/
theorem pathwiseItoFormula_of_mem_𝒞_qvAlong
    (F : ℝ → ℝ) (hf : ContDiff ℝ 2 F)
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (hX : X ∈ 𝒞_qvAlong P)
    (T : NNReal) :
    F (X T) - F (X 0) =
      pathwiseItoIntegralAlong (fun t ↦ deriv F (X t)) X P T +
        pathwiseItoCorrectionAlong F X P T := by
  simpa [mem_𝒞_qvAlong_iff] using
    pathwiseItoFormula F hf X P ((mem_𝒞_qvAlong_iff X).1 hX) T

/-- On each truncated dyadic row, the left-point sum for `Y dX` equals the endpoint
product increment minus the left-point sum for `X dY` and the mixed increment sum. -/
private lemma dyadicProductRowDecomposition
    (X Y : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    partitionPathwiseItoApproximationUpTo Y X TimePartition.dyadicPartitionSequence T n =
      X T * Y T - X 0 * Y 0 -
        partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n -
        partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n := by
  let point : ℕ → NNReal := fun k ↦ min (TimePartition.dyadicPartitionSequence n k) T
  let m := partitionBoundIndex TimePartition.dyadicPartitionSequence n T
  have hpoint_zero : point 0 = 0 := by
    -- Proof comment: truncating the dyadic row at `T` still leaves the initial point at `0`.
    simp [point, TimePartition.dyadicPartitionSequence]
  have hpoint_bound : point m = T := by
    -- Proof comment: the cutoff index is chosen so that the corresponding dyadic point has
    -- already reached `T`.
    exact min_eq_right (le_partitionBoundIndex_time TimePartition.dyadicPartitionSequence n T)
  have hpoint_left : ∀ k, k < m → point k = TimePartition.dyadicPartitionSequence n k := by
    intro k hk
    -- Proof comment: before the cutoff index each left endpoint still lies below `T`, so the
    -- truncation by `min T` does not change it.
    exact min_eq_left
      ((lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence n k T).mp hk).le
  have htelescoping :
      X (point m) * Y (point m) =
        X (point 0) * Y (point 0) +
          Finset.sum (Finset.range m) fun k ↦
            (X (point (k + 1)) * Y (point (k + 1)) - X (point k) * Y (point k)) := by
    -- Proof comment: telescope the product increments along the truncated dyadic row.
    exact Finset.eq_sum_range_sub (fun k ↦ X (point k) * Y (point k)) m
  have hprod :
      X T * Y T - X 0 * Y 0 =
        partitionPathwiseItoApproximationUpTo Y X TimePartition.dyadicPartitionSequence T n +
          partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n +
          partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n := by
    calc
      X T * Y T - X 0 * Y 0
          = X (point m) * Y (point m) - X (point 0) * Y (point 0) := by
              rw [hpoint_bound, hpoint_zero]
      _ =
          Finset.sum (Finset.range m) fun k ↦
            (X (point (k + 1)) * Y (point (k + 1)) - X (point k) * Y (point k)) := by
              linarith only [htelescoping]
      _ =
          Finset.sum (Finset.range m) fun k ↦
            (Y (TimePartition.dyadicPartitionSequence n k) *
                (X (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  X (TimePartition.dyadicPartitionSequence n k)) +
              X (TimePartition.dyadicPartitionSequence n k) *
                (Y (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  Y (TimePartition.dyadicPartitionSequence n k)) +
              (X (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  X (TimePartition.dyadicPartitionSequence n k)) *
                (Y (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  Y (TimePartition.dyadicPartitionSequence n k))) := by
              -- Proof comment: rewrite each telescoping product increment in the standard
              -- `ΔX`, `ΔY` form at the current dyadic row.
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : k < m := Finset.mem_range.mp hk
              rw [hpoint_left k hk']
              change
                X (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) *
                    Y (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  X (TimePartition.dyadicPartitionSequence n k) * Y (TimePartition.dyadicPartitionSequence n k) =
                _
              ring
      _ =
          partitionPathwiseItoApproximationUpTo Y X TimePartition.dyadicPartitionSequence T n +
            partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n +
            partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n := by
              -- Proof comment: regroup the three finite sums back into the owner declarations.
              simp [partitionPathwiseItoApproximationUpTo, ProbabilityTheory.PathwiseIto.leftPartitionSum,
                partitionQuadraticCovariationSum, m,
                Finset.sum_add_distrib, add_assoc]
  linarith only [hprod]

/-- Convergence of the dyadic sums for `X dY` and the mixed increment sums gives a
realization of `Y dX` by subtracting both limits from the endpoint product increment. -/
private lemma hasPathwiseItoIntegralAlong_swap_of_quadraticCovariation
    {X Y : ContinuousMap NNReal ℝ}
    (hItoXY :
      HasPathwiseItoIntegralAlong
        X
        Y
        TimePartition.dyadicPartitionSequence
        (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence))
    (covXY : ContinuousMap NNReal ℝ)
    (hcovXY : HasQuadraticCovariationAlong X Y covXY) :
    HasPathwiseItoIntegralAlong
      Y
      X
      TimePartition.dyadicPartitionSequence
      (fun T ↦
        X T * Y T - X 0 * Y 0 -
          (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T + covXY T)) := by
  intro T
  have hsum :
      Tendsto
        (fun n ↦
          partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n +
            partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n)
        atTop
        (nhds
          (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T + covXY T)) := by
    -- Proof comment: add the convergent `X dY` sums and the convergent bracket sums termwise.
    exact (hItoXY.tendsto T).add (HasQuadraticCovariationAlong.tendsto_partition_sum hcovXY T)
  have hreverse :
      Tendsto
        (fun n ↦
          X T * Y T - X 0 * Y 0 -
            (partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n +
              partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n))
        atTop
        (nhds
          (X T * Y T - X 0 * Y 0 -
            (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T + covXY T))) := by
    -- Proof comment: subtract the convergent deterministic-plus-bracket term from the constant
    -- endpoint product term.
    exact tendsto_const_nhds.sub hsum
  -- Proof comment: rewrite the left-hand side through the finite-row product decomposition.
  have hrow : partitionPathwiseItoApproximationUpTo Y X TimePartition.dyadicPartitionSequence T =
      fun n ↦
        X T * Y T - X 0 * Y 0 -
          (partitionPathwiseItoApproximationUpTo X Y TimePartition.dyadicPartitionSequence T n +
            partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence X Y T n) := by
    funext n
    simpa only [sub_sub, add_assoc] using dyadicProductRowDecomposition X Y T n
  rwa [← hrow] at hreverse

-- Proof sketch: rewrite the `Y dX` row by the finite dyadic product decomposition, compare its
-- two limits, and rearrange the resulting scalar identity.
/-- If `⟨X,Y⟩` is a continuous dyadic quadratic covariation path and both dyadic left-point
sums converge to their canonical pathwise Itô integrals, then at each `T ≥ 0`,
`X_T Y_T = X_0 Y_0 + ∫_0^T Y_s dX_s + ∫_0^T X_s dY_s + ⟨X,Y⟩_T`,
where the Itô terms are expressed by `pathwiseItoIntegralAlong`. -/
theorem dyadicPathwiseItoProductRule
    {X Y : ContinuousMap NNReal ℝ}
    (covXY : ContinuousMap NNReal ℝ)
    (hcovXY : HasQuadraticCovariationAlong X Y covXY)
    (hItoYX :
      HasPathwiseItoIntegralAlong
        Y
        X
        TimePartition.dyadicPartitionSequence
        (pathwiseItoIntegralAlong Y X TimePartition.dyadicPartitionSequence))
    (hItoXY :
      HasPathwiseItoIntegralAlong
        X
        Y
        TimePartition.dyadicPartitionSequence
        (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence))
    (T : NNReal) :
    X T * Y T =
      X 0 * Y 0 +
        pathwiseItoIntegralAlong Y X TimePartition.dyadicPartitionSequence T +
        pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T +
        covXY T := by
  have hswap :
      HasPathwiseItoIntegralAlong
        Y
        X
        TimePartition.dyadicPartitionSequence
        (fun T ↦
          X T * Y T - X 0 * Y 0 -
            (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T + covXY T)) :=
    hasPathwiseItoIntegralAlong_swap_of_quadraticCovariation hItoXY covXY hcovXY
  have hlimit :
      pathwiseItoIntegralAlong Y X TimePartition.dyadicPartitionSequence T =
        X T * Y T - X 0 * Y 0 -
          (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T + covXY T) :=
    tendsto_nhds_unique (hItoYX.tendsto T) (hswap.tendsto T)
  -- Proof comment: rearrange the limit identity into the textbook product rule.
  linarith only [hlimit]

/-- If `X - Y` and `X + Y` lie in `𝒞_qv`, then the dyadic quadratic covariation
`⟨X,Y⟩` is available by polarization, and whenever the canonical dyadic pathwise Itô integrals of
`Y` against `X` and of `X` against `Y` satisfy their defining convergence, the product rule
`X_T Y_T = X_0 Y_0 + ∫_0^T Y_s dX_s + ∫_0^T X_s dY_s + ⟨X,Y⟩_T`
holds for every `T ≥ 0`, with the Itô terms written as
`pathwiseItoIntegralAlong`. -/
theorem dyadicPathwiseItoProductRule_of_hasContinuousSquareVariation
    {X Y : ContinuousMap NNReal ℝ}
    (hXmY : HasContinuousSquareVariation (X - Y))
    (hXpY : HasContinuousSquareVariation (X + Y))
    (hItoYX :
      HasPathwiseItoIntegralAlong
        Y
        X
        TimePartition.dyadicPartitionSequence
        (pathwiseItoIntegralAlong Y X TimePartition.dyadicPartitionSequence))
    (hItoXY :
      HasPathwiseItoIntegralAlong
        X
        Y
        TimePartition.dyadicPartitionSequence
        (pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence))
    (T : NNReal) :
    ∃ covXY : ContinuousMap NNReal ℝ,
      HasQuadraticCovariationAlong X Y covXY ∧
        X T * Y T =
          X 0 * Y 0 +
            pathwiseItoIntegralAlong Y X TimePartition.dyadicPartitionSequence T +
            pathwiseItoIntegralAlong X Y TimePartition.dyadicPartitionSequence T +
            covXY T := by
  obtain ⟨covXY, hcovXY⟩ :=
    exists_quadratic_covariation_along_of_hasContinuousSquareVariation hXmY hXpY
  exact ⟨covXY, hcovXY,
    dyadicPathwiseItoProductRule covXY hcovXY hItoYX hItoXY T⟩
