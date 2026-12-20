/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

/-!
# Log-sum-exp smoothing of a maximum of inner products

For a finite family of vectors, `smoothMaxInnerApproximation` applies the
scaled log-sum-exp function to their inner products with the argument. For
a nonempty family, the maximum of these scores is the real value of the support
function of the family's range. The smoothed value lies between that maximum
and the maximum plus `μ log N`, where `μ > 0` is the smoothing parameter and
`N` is the number of indices.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

universe u v

section

variable {ι : Type v} [Fintype ι]
variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unshifted log-sum-exp smoothing of `x ↦ max_i ⟪a i, x⟫` for a nonempty finite
family of vectors in a real inner-product space. For a positive parameter `μ`, it applies
`η μ` to the score vector `i ↦ ⟪a i, x⟫` to give `μ log (∑ i, exp (⟪a i, x⟫ / μ))`.
The formula is defined for any finite index type. -/
def smoothMaxInnerApproximation (a : ι → E) (μ : PosReal) : E → ℝ :=
  fun x ↦ η μ (WithLp.toLp 2 fun i ↦ ⟪a i, x⟫)

/-- The smoothing map is the positive-parameter potential `η μ` applied to the
inner-product score vector `i ↦ ⟪a i, x⟫`. -/
@[simp] theorem smoothMaxInnerApproximation_def (a : ι → E) (μ : PosReal) :
    smoothMaxInnerApproximation a μ =
      fun x ↦ η μ (WithLp.toLp 2 fun i ↦ ⟪a i, x⟫) := by
  rfl

/-- Evaluating the smoothing at `x` gives `μ log (∑ i, exp (⟪a i, x⟫ / μ))`. -/
@[simp] theorem smoothMaxInnerApproximation_apply (a : ι → E) (μ : PosReal) (x : E) :
    smoothMaxInnerApproximation a μ x =
      (μ : ℝ) * Real.log (∑ i : ι, Real.exp (⟪a i, x⟫ / (μ : ℝ))) := by
  simpa [smoothMaxInnerApproximation] using
    (eta_apply μ (WithLp.toLp 2 fun i ↦ ⟪a i, x⟫))

/-- The smoothing map equals the function `x ↦ μ log (∑ i, exp (⟪a i, x⟫ / μ))`. -/
theorem smoothMaxInnerApproximation_eq_logSumExp (a : ι → E) (μ : PosReal) :
    smoothMaxInnerApproximation a μ =
      fun x ↦
        (μ : ℝ) * Real.log (∑ i : ι, Real.exp (⟪a i, x⟫ / (μ : ℝ))) := by
  funext x
  exact smoothMaxInnerApproximation_apply a μ x

end

/-- With positive parameter `μ`, log-sum-exp smoothing of a finite nonempty family agrees with
`η μ` on its inner-product scores reindexed along `e : ι ≃ Fin n`. -/
lemma smoothMaxInnerApproximation_eq_eta_reindexed_scores
    {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (e : ι ≃ Fin n) (a : ι → E) (μ : PosReal) (x : E) :
    smoothMaxInnerApproximation a μ x =
      η μ (WithLp.toLp 2 fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) := by
  have hsum :
      ∑ i : ι, Real.exp (inner ℝ (a i) x / (μ : ℝ)) =
        ∑ j : Fin n, Real.exp (inner ℝ (a (e.symm j)) x / (μ : ℝ)) := by
    -- Transport the finite exponential sum across the equivalence `e`.
    exact Fintype.sum_equiv e
      (fun i : ι ↦ Real.exp (inner ℝ (a i) x / (μ : ℝ)))
      (fun j : Fin n ↦ Real.exp (inner ℝ (a (e.symm j)) x / (μ : ℝ)))
      (fun i ↦ by simp)
  -- Once the sum is reindexed, both sides are the same `μ log` expression.
  rw [smoothMaxInnerApproximation_apply, eta_apply]
  simpa using congrArg (fun t : ℝ ↦ (μ : ℝ) * Real.log t) hsum

namespace SupportFunction

variable {ι : Type v} [Fintype ι] [Nonempty ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reindexing a finite nonempty family along `e : ι ≃ Fin n` identifies the real value of
the primal support function of its range at `x` with the maximum of the reindexed
inner-product scores. -/
lemma support_function_primal_range_toReal_eq_coordinateMaximum_scores
    {n : ℕ} [NeZero n] (e : ι ≃ Fin n) (a : ι → E) (x : E) :
    (support_function_primal (Set.range a) x).toReal =
      coordinateMaximum (WithLp.toLp 2 fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) := by
  have hsupport :
      (support_function_primal (Set.range a) x).toReal =
        sSup (Set.range fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) := by
    have hscore_range :
        Set.range (fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) =
          Set.range (fun i : ι ↦ inner ℝ (a i) x) := by
      -- Reindexing preserves the finite set of scores.
      ext t
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, by simp⟩
    have hsSup :
        (support_function_primal (Set.range a) x).toReal =
          sSup (Set.range fun i : ι ↦ inner ℝ (a i) x) := by
      -- Convert the already-proved finite maximum formula to the corresponding `sSup` statement.
      calc
        (support_function_primal (Set.range a) x).toReal =
            Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ inner ℝ (a i) x) :=
          support_function_primal_range_toReal_eq_sup_inner a x
        _ = sSup (Set.range fun i : ι ↦ inner ℝ (a i) x) := by
          simpa using
            (Finset.sup'_eq_csSup_image Finset.univ Finset.univ_nonempty
              (fun i : ι ↦ inner ℝ (a i) x))
    rw [hscore_range]
    exact hsSup
  have hcoordinate :
      coordinateMaximum (WithLp.toLp 2 fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) =
        sSup (Set.range fun j : Fin n ↦ inner ℝ (a (e.symm j)) x) := by
    -- `coordinateMaximum` is the finite supremum of this same score vector.
    simpa [coordinateMaximum_def] using
      (Finset.sup'_eq_csSup_image Finset.univ Finset.univ_nonempty
        (fun j : Fin n ↦ inner ℝ (a (e.symm j)) x))
  exact hsupport.trans hcoordinate.symm

/-- For a finite nonempty family in a real inner-product space and a positive parameter `μ`,
its unshifted log-sum-exp smoothing lies between the real primal support value of the family's
range and that value plus `μ log (Fintype.card ι)` in every direction. -/
theorem support_function_primal_range_toReal_smoothing_bounds
    (a : ι → E) (μ : PosReal) (x : E) :
    (support_function_primal (Set.range a) x).toReal ≤ smoothMaxInnerApproximation a μ x ∧
      smoothMaxInnerApproximation a μ x ≤
        (support_function_primal (Set.range a) x).toReal +
          (μ : ℝ) * Real.log (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  let u : EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    WithLp.toLp 2 fun j ↦ inner ℝ (a (e.symm j)) x
  have hsupport :
      (support_function_primal (Set.range a) x).toReal = coordinateMaximum u := by
    exact support_function_primal_range_toReal_eq_coordinateMaximum_scores e a x
  have hsmooth : smoothMaxInnerApproximation a μ x = η μ u := by
    exact smoothMaxInnerApproximation_eq_eta_reindexed_scores e a μ x
  have hcentered :
      0 ≤ η μ (centeredByCoordinateMaximum u) ∧
        η μ (centeredByCoordinateMaximum u) ≤ (μ : ℝ) * Real.log (Fintype.card ι : ℝ) :=
    eta_centeredByCoordinateMaximum_bounds μ u
  have hshift :
      η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u) :=
    eta_eq_coordinateMaximum_add_eta_centered μ u
  constructor
  · -- The centered remainder in the max-shift identity is nonnegative.
    rw [hsupport, hsmooth, hshift]
    exact le_add_of_nonneg_right hcentered.1
  · -- The upper bound is the same stable decomposition plus the cardinality bound on the centered
    -- remainder.
    rw [hsupport, hsmooth, hshift]
    exact add_le_add_right hcentered.2 (coordinateMaximum u)

end SupportFunction
