/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.PartialDeriv
public import ReasLib.Probability.Process.DyadicPartition
public import ReasLib.Probability.Process.PathwiseIntegral
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose
import Mathlib.Topology.Algebra.Monoid

/-!
# Dyadic pathwise Itô integrals in Euclidean space

For a continuous Euclidean path and a real-valued function, the dyadic sums pair
the gradient at each left endpoint with the corresponding vector increment.
Their limit defines the multidimensional pathwise integral when the sums converge.
If each coordinate integral exists, the multidimensional integral equals the
sum of those scalar integrals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace ProbabilityTheory.PathwiseIto

open TimePartition (dyadicPartitionSequence)

variable {d : ℕ}

/-- The canonical Euclidean model of a continuous `d`-dimensional path
on `[0, ∞)`. -/
abbrev VectorPathSpace (d : ℕ) := ContinuousMap NNReal (EuclideanSpace ℝ (Fin d))

/-- The `i`-th scalar coordinate path of a continuous vector-valued
path. -/
noncomputable abbrev vectorPathComponent (X : VectorPathSpace d) (i : Fin d) :
    ContinuousMap NNReal ℝ :=
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  ContinuousMap.comp ⟨proj, proj.continuous⟩ X

/-- Evaluating `vectorPathComponent X i` at time `t` returns the `i`-th
coordinate `X t i`. -/
theorem vectorPathComponent_apply
    (X : VectorPathSpace d) (i : Fin d) (t : NNReal) :
    vectorPathComponent X i t = X t i := rfl

/-- The dyadic left-point Riemann sum for the multidimensional pathwise
Itô integral of `∇F(X)` on `[0, T]`. -/
noncomputable def dyadicMultidimensionalItoApproximationUpTo
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
    ∑ i : Fin d,
      ReasLib.coordinatePartialDeriv F i (X (dyadicPartitionSequence n k)) *
        (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
          X (dyadicPartitionSequence n k) i)

/-- The pathwise multidimensional Itô integral is the process obtained
from the `limUnder` of the dyadic left-point sums. -/
noncomputable def pathwiseMultidimensionalItoIntegral
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d) : NNReal → ℝ :=
  fun T ↦ limUnder atTop (dyadicMultidimensionalItoApproximationUpTo F X T)

/-- Evaluating `pathwiseMultidimensionalItoIntegral` gives the `limUnder`
of the dyadic multidimensional Itô sums. -/
theorem pathwiseMultidimensionalItoIntegral_def
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d) (T : NNReal) :
    pathwiseMultidimensionalItoIntegral F X T =
      limUnder atTop (dyadicMultidimensionalItoApproximationUpTo F X T) := rfl

-- Proof sketch: expand both dyadic sums, evaluate the coordinate-path terms, and interchange the
-- two finite summations.
/-- Expanding the multidimensional dyadic Itô sum shows that it is the finite sum of the dyadic
coordinate approximation sums of `∂ₖ F (X_s)` against the coordinate paths `Xᵏ`. -/
theorem dyadicMultidimensionalItoApproximationUpTo_eq_sum_coordinateIntegrals
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    dyadicMultidimensionalItoApproximationUpTo F X T n =
      ∑ k : Fin d,
        partitionPathwiseItoApproximationUpTo
          (fun t ↦ ReasLib.coordinatePartialDeriv F k (X t))
          (vectorPathComponent X k)
          dyadicPartitionSequence
          T
          n := by
  rw [dyadicMultidimensionalItoApproximationUpTo, Finset.sum_comm]
  simp only [partitionPathwiseItoApproximationUpTo, leftPartitionSum, vectorPathComponent_apply]

-- Proof sketch: the previous identity rewrites the multidimensional dyadic approximations as a
-- finite sum of the coordinate dyadic approximations. The coordinate convergence hypotheses then
-- give convergence of the whole finite sum, and `pathwiseMultidimensionalItoIntegral` is the
-- corresponding `limUnder`.
/-- If one chooses dyadic pathwise Itô realizations of the coordinate integrals
`∫₀ᵀ ∂ₖ F (Xₛ) dXₛᵏ`, then the multidimensional dyadic integral `∫₀ᵀ ∇F(Xₛ) dXₛ`
is the finite sum of those chosen realizations. -/
theorem pathwiseMultidimensionalItoIntegral_eq_sum_of_coordinateRealizations
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d)
    (Ito : Fin d → NNReal → ℝ)
    (hIto :
      ∀ k : Fin d,
        HasPathwiseItoIntegralAlong
          (fun t ↦ ReasLib.coordinatePartialDeriv F k (X t))
          (vectorPathComponent X k)
          dyadicPartitionSequence
          (Ito k)) :
    pathwiseMultidimensionalItoIntegral F X = fun T ↦ ∑ k : Fin d, Ito k T := by
  funext T
  let H : Fin d → NNReal → ℝ := fun k t ↦ ReasLib.coordinatePartialDeriv F k (X t)
  have hsum :
      Tendsto
        (fun n ↦
          ∑ k : Fin d,
            partitionPathwiseItoApproximationUpTo
              (H k)
              (vectorPathComponent X k)
              dyadicPartitionSequence
              T
              n)
        atTop
        (nhds (∑ k : Fin d, Ito k T)) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    simpa [H] using (hIto k).tendsto T
  have hEq :
      (fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n) =
        fun n ↦
          ∑ k : Fin d,
            partitionPathwiseItoApproximationUpTo
              (H k)
              (vectorPathComponent X k)
              dyadicPartitionSequence
              T
              n := by
    funext n
    simpa [H] using dyadicMultidimensionalItoApproximationUpTo_eq_sum_coordinateIntegrals F X T n
  simpa [pathwiseMultidimensionalItoIntegral_def, hEq] using hsum.limUnder_eq

-- Proof sketch: choose a realization of each coordinate integral, apply the previous theorem,
-- and then rewrite each chosen realization to the canonical limit `pathwiseItoIntegralAlong`.
/-- If the coordinate dyadic pathwise Itô integrals
`∫₀ᵀ ∂ₖ F (Xₛ) dXₛᵏ` exist, then the multidimensional dyadic integral
`∫₀ᵀ ∇F(Xₛ) dXₛ` is the finite sum of the canonical coordinate integrals. -/
theorem pathwiseMultidimensionalItoIntegral_eq_sum_of_coordinateIntegrals
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (X : VectorPathSpace d)
    (hIto :
      ∀ k : Fin d,
        ∃ I : NNReal → ℝ,
          HasPathwiseItoIntegralAlong
            (fun t ↦ ReasLib.coordinatePartialDeriv F k (X t))
            (vectorPathComponent X k)
            dyadicPartitionSequence
            I) :
    pathwiseMultidimensionalItoIntegral F X =
      fun T ↦
        ∑ k : Fin d,
          pathwiseItoIntegralAlong
            (fun t ↦ ReasLib.coordinatePartialDeriv F k (X t))
            (vectorPathComponent X k)
            dyadicPartitionSequence
            T := by
  classical
  choose Ito hIto using hIto
  rw [pathwiseMultidimensionalItoIntegral_eq_sum_of_coordinateRealizations F X Ito hIto]
  funext T
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using
    (congrArg (fun I : NNReal → ℝ ↦ I T) ((hIto k).eq_pathwiseItoIntegralAlong)).symm

/-- Expanding `dyadicMultidimensionalItoApproximationUpTo` gives the dyadic left-point gradient
sum on `[0,T]`. -/
theorem dyadicMultidimensionalItoApproximationUpTo_def
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) (n : ℕ) :
    dyadicMultidimensionalItoApproximationUpTo F X T n =
      Finset.sum (Finset.range (partitionBoundIndex dyadicPartitionSequence n T)) fun k ↦
        ∑ i : Fin d,
          ReasLib.coordinatePartialDeriv F i (X (dyadicPartitionSequence n k)) *
            (X (partitionNextPointUpTo dyadicPartitionSequence n k T) i -
              X (dyadicPartitionSequence n k) i) := rfl

/-- Any concrete limit of the dyadic multidimensional Itô sums
identifies the canonical pathwise multidimensional Itô integral at the fixed horizon `T`. -/
theorem pathwiseMultidimensionalItoIntegral_eq_of_tendsto
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (X : VectorPathSpace d) (T : NNReal) {L : ℝ}
    (hlim :
      Tendsto
        (fun n ↦ dyadicMultidimensionalItoApproximationUpTo F X T n)
        atTop
        (nhds L)) :
    pathwiseMultidimensionalItoIntegral F X T = L := by
  -- Unfold the canonical integral and rewrite the `limUnder` through the genuine limit `hlim`.
  rw [pathwiseMultidimensionalItoIntegral_def, hlim.limUnder_eq]

end ProbabilityTheory.PathwiseIto
