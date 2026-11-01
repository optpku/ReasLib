import FirstOrderMethodsOptimization_Beck_2017.Chap10.Proposition_10_59
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap10.Lemma_10_61
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Group.Real
import ReasLib.Analysis.InnerProductSpace.StrongDual
import ReasLib.MergeRecovery.PrivateAccess

local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 10.59 is `source-facing` in the Chapter 10 dual-norm-attainment API.

Domain sampling:
- source-facing owner: `Λ[·] = primalCounterparts` from Lemma 10.61;
- source-facing characterization: `mem_primalCounterparts_iff` from Definition 10.63;
- derived owner API: `norm_eq_one_of_mem_primalCounterparts` and
  `apply_eq_norm_of_mem_primalCounterparts` from Lemma 10.61;
- ambient canonical map: `toDualMap` from the Riesz representation API.

The primitive data are only the vector `a : E`. The source proposition is therefore best stated
directly on the existing Chapter 10 owner `Λ[toDualMap ℝ E a]`, with the normalized vector formula
proved from the owner lemmas and the equality case in Cauchy-Schwarz, rather than by introducing a
separate Euclidean-subdifferential bridge theorem as a second public layer. -/

-- Proof sketch: membership of `x` in `Λ[toDualMap ℝ E a]` gives `‖x‖ = 1` and
-- `⟪a, x⟫ = ‖a‖` via the owner lemmas `norm_eq_one_of_mem_primalCounterparts` and
-- `apply_eq_norm_of_mem_primalCounterparts`. This is the equality case of Cauchy-Schwarz, so
-- `x` must be the positive normalized multiple `‖a‖⁻¹ • a`. The converse is immediate from
-- `‖toDualMap ℝ E a‖ = ‖a‖` and the defining inequalities of `Λ[·]`.
/- Helper for Proposition 10.59: the normalized nonzero vector has Euclidean norm `1`. -/
lemma normalized_norm_eq_one
    {a : E} (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  have hnorma : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  -- Compute the norm of the normalized vector directly from `norm_smul`.
  calc
    ‖‖a‖⁻¹ • a‖ = ‖‖a‖⁻¹‖ * ‖a‖ := norm_smul _ _
    _ = ‖a‖⁻¹ * ‖a‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    _ = 1 := by rw [inv_mul_cancel₀ hnorma]

/- Helper for Proposition 10.59: the normalized vector belongs to the primal-counterpart set of
`toDualMap ℝ E a`. -/
theorem source0_primalCounterparts_toDualMap_eq_singleton_normalized
    {a : E} (ha : a ≠ 0) :
    Λ[toDualMap ℝ E a] = ({‖a‖⁻¹ • a} : Set E) := by
  ext x
  constructor
  · intro hx
    -- The source owner lemmas reduce any member to the normalized vector.
    have hx_eq : x = ‖a‖⁻¹ • a :=
      eq_normalized_of_mem_primalCounterparts_toDualMap ha hx
    simpa [Set.mem_singleton_iff] using hx_eq
  · intro hx
    -- The normalized vector satisfies the defining primal-counterpart equalities.
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact normalized_toDualMap_mem_primalCounterparts ha

end
