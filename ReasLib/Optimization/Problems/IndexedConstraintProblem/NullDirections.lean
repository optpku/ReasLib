/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.LinearizedFeasibility

/-!
# Linearized and sequential null directions

A linearized null direction is a nonzero linearized feasible direction that
annihilates the derivatives of tight inequalities with positive multipliers. At
a Karush–Kuhn–Tucker pair, a sequential null direction is tangent to the feasible
slice that keeps those inequalities tight. With differentiable active constraints,
sequential null directions are linearized null directions. The module also
characterizes the sequential witnesses using a vanishing weighted constraint sum.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.3.
-/

@[expose] public noncomputable section
open Filter
open scoped BigOperators

namespace ReasLib.IndexedConstraintProblem

variable {ι X : Type*} {E I : Set ι} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonzero linearized feasible directions whose derivatives vanish on every binding
inequality with a strictly positive multiplier. -/
def linearizedNullDirections (P : IndexedConstraintProblem ι X E I) (x : X) (lam : ι → ℝ) : Set X :=
  {d | d ∈ P.linearizedFeasibleDirectionSet x ∧ d ≠ 0 ∧
    ∀ i ∈ P.positiveActiveInequalityIndices x lam, P.linearizedConstraintPairing x d i = 0}

/-- A linearized null direction is a nonzero linearized feasible direction whose pairing
vanishes for each active inequality with a strictly positive multiplier. -/
theorem mem_linearizedNullDirections_iff (P : IndexedConstraintProblem ι X E I)
    (x : X) (lam : ι → ℝ) (d : X) :
    d ∈ P.linearizedNullDirections x lam ↔
      d ∈ P.linearizedFeasibleDirectionSet x ∧ d ≠ 0 ∧
        ∀ i ∈ P.positiveActiveInequalityIndices x lam, P.linearizedConstraintPairing x d i = 0 :=
  Iff.rfl

/-- At a feasible point with differentiable active constraints, a nonzero direction is
linearized null exactly when its pairings vanish on equalities and positive-multiplier
active inequalities and are nonnegative on the remaining active inequalities. -/
theorem mem_linearizedNullDirections_iff_explicit (P : IndexedConstraintProblem ι X E I)
    (x : X) (lam : ι → ℝ) (d : X) :
    d ∈ P.linearizedNullDirections x lam ↔
      x ∈ P.toMinimizationProblem.feasibleSet ∧
        P.HasDifferentiableActiveConstraintsAt x ∧ d ≠ 0 ∧
          (∀ i ∈ P.equalityIndices ∪ P.positiveActiveInequalityIndices x lam,
            P.linearizedConstraintPairing x d i = 0) ∧
          ∀ i ∈ P.activeInequalityIndices x \ P.positiveActiveInequalityIndices x lam,
            0 ≤ P.linearizedConstraintPairing x d i := by
  rw [P.mem_linearizedNullDirections_iff, P.mem_linearizedFeasibleDirectionSet_iff_explicit]
  constructor
  · rintro ⟨⟨hx, hdiff, heq, hineq⟩, hne, hpos⟩
    refine ⟨hx, hdiff, hne, ?_, fun i hi ↦ hineq i hi.1⟩
    rintro i (hi | hi)
    · exact heq i hi
    · exact hpos i hi
  · rintro ⟨hx, hdiff, hne, hzero, hnonneg⟩
    refine ⟨⟨hx, hdiff, fun i hi ↦ hzero i (Or.inl hi), ?_⟩, hne,
      fun i hi ↦ hzero i (Or.inr hi)⟩
    intro i hi
    by_cases hpos : i ∈ P.positiveActiveInequalityIndices x lam
    · exact (hzero i (Or.inr hpos)).ge
    · exact hnonneg i ⟨hi, hpos⟩

/-- Linearized null directions in particular satisfy the linearized feasibility conditions. -/
theorem linearizedNullDirections_subset (P : IndexedConstraintProblem ι X E I)
    (x : X) (lam : ι → ℝ) : P.linearizedNullDirections x lam ⊆ P.linearizedFeasibleDirectionSet x :=
  fun _ hd ↦ hd.1

/-- A null-direction witness consists of positive real steps tending to zero and directions
tending to `d`. Each step from `x` stays feasible and keeps every equality and every
positive-multiplier active inequality tight. -/
def IsNullDirectionSeq (P : IndexedConstraintProblem ι X E I) (x : X) (lam : ι → ℝ)
    (d : X) (v : ℕ → X) (t : ℕ → ℝ) : Prop :=
  (∀ k, 0 < t k) ∧
    (∀ k, x + t k • v k ∈ P.toMinimizationProblem.feasibleSet) ∧
    (∀ k i, i ∈ E ∪ P.positiveActiveInequalityIndices x lam →
      P.constraint i (x + t k • v k) = 0) ∧
    Tendsto v atTop (nhds d) ∧ Tendsto t atTop (nhds 0)

/-- Feasibility of a null-direction witness forces every remaining active inequality
to be nonnegative at each step point. -/
theorem IsNullDirectionSeq.nonneg_of_mem_active_diff
    {P : IndexedConstraintProblem ι X E I} {x d : X} {lam : ι → ℝ}
    {v : ℕ → X} {t : ℕ → ℝ} (h : P.IsNullDirectionSeq x lam d v t) :
    ∀ k i, i ∈ P.activeInequalityIndices x \ P.positiveActiveInequalityIndices x lam →
      0 ≤ P.constraint i (x + t k • v k) := by
  rcases h with ⟨_, hfeas, _, _, _⟩
  intro k i hi
  exact ((P.mem_feasibleSet_iff (x + t k • v k)).1 (hfeas k)).2 i
    ((P.mem_activeInequalityIndices_iff x i).1 hi.1).1

variable [Fintype ι] {n : ℕ}

/-- If the Euclidean KKT multiplier at a point is unique, any two KKT multipliers
at that point give the same set of linearized null directions. -/
theorem linearizedNullDirections_eq_of_uniqueKKTMultiplier
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I) (x : Fin n → ℝ)
    (h_unique : ∀ lam₁ lam₂ : ι → ℝ,
      P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam₁ →
      P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam₂ → lam₁ = lam₂)
    (lam₁ lam₂ : ι → ℝ)
    (h₁ : P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam₁)
    (h₂ : P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam₂) :
    P.linearizedNullDirections x lam₁ = P.linearizedNullDirections x lam₂ := by
  rw [h_unique lam₁ lam₂ h₁ h₂]

/-- At a Euclidean KKT pair, a sequential null direction is a nonzero vector admitting
positive-step witnesses that stay feasible and keep the required constraints tight. -/
def IsSequentialNullDirectionAt (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (lam : ι → ℝ) (d : Fin n → ℝ) : Prop :=
  P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam ∧ d ≠ 0 ∧
    ∃ v : ℕ → Fin n → ℝ, ∃ t : ℕ → ℝ, P.IsNullDirectionSeq x lam d v t

/-- Nonzero directions at a KKT pair that are positive tangent to the feasible set
with all equalities and positive-multiplier active inequalities held tight. -/
def sequentialNullDirections (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (lam : ι → ℝ) : Set (Fin n → ℝ) :=
  {d | P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam ∧ d ≠ 0 ∧
    d ∈ posTangentConeAt
      {z | z ∈ P.toMinimizationProblem.feasibleSet ∧
        ∀ i ∈ E ∪ P.positiveActiveInequalityIndices x lam, P.constraint i z = 0} x}

/-- The positive tangent to the constrained slice is equivalently witnessed by feasible
positive steps along which every required constraint stays tight. -/
theorem mem_sequentialNullDirections_iff (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x d : Fin n → ℝ) (lam : ι → ℝ) :
    d ∈ P.sequentialNullDirections x lam ↔ P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam ∧
      d ≠ 0 ∧ ∃ v : ℕ → Fin n → ℝ, ∃ t : ℕ → ℝ,
        (∀ k, 0 < t k) ∧ (∀ k, x + t k • v k ∈ P.toMinimizationProblem.feasibleSet) ∧
        (∀ k i, i ∈ E ∪ P.positiveActiveInequalityIndices x lam →
          P.constraint i (x + t k • v k) = 0) ∧
        Tendsto v atTop (nhds d) ∧ Tendsto t atTop (nhds 0) := by
  constructor
  · rintro ⟨hkkt, hd, hcone⟩
    obtain ⟨v, t, ht, hseq, hvlim, htlim⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hcone
    exact ⟨hkkt, hd, v, t, ht, fun k ↦ (hseq k).1, fun k ↦ (hseq k).2, hvlim, htlim⟩
  · rintro ⟨hkkt, hd, v, t, ht, hfeas, hactive, hvlim, htlim⟩
    exact ⟨hkkt, hd, mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨v, t, ht, fun k ↦ ⟨hfeas k, hactive k⟩, hvlim, htlim⟩⟩

/-- Every sequential null direction belongs to the positive tangent to the original feasible set. -/
theorem sequentialNullDirections_subset (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (lam : ι → ℝ) :
    P.sequentialNullDirections x lam ⊆ posTangentConeAt P.toMinimizationProblem.feasibleSet x := by
  intro d hd
  obtain ⟨_, _, v, t, ht, hfeas, _, hvlim, htlim⟩ := (P.mem_sequentialNullDirections_iff x d lam).mp hd
  exact mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨v, t, ht, hfeas, hvlim, htlim⟩

/-- Membership in the sequential null direction set is equivalent to the KKT,
nonzero-direction, and sequence-witness conditions. -/
theorem mem_sequentialNullDirections_iff_isSequentialNullDirectionAt
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x d : Fin n → ℝ) (lam : ι → ℝ) :
    d ∈ P.sequentialNullDirections x lam ↔ P.IsSequentialNullDirectionAt x lam d :=
  P.mem_sequentialNullDirections_iff x d lam

/-- If all active constraints are differentiable at the base point, every sequential
null direction there is a linearized null direction for the same multiplier. -/
theorem sequentialNullDirections_subset_linearizedNullDirections
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (lam : ι → ℝ) (hdiff : P.HasDifferentiableActiveConstraintsAt x) :
    P.sequentialNullDirections x lam ⊆ P.linearizedNullDirections x lam := by
  intro d hd
  obtain ⟨hkkt, hne, v, t, ht, _, hzero, hvlim, htlim⟩ :=
    (P.mem_sequentialNullDirections_iff x d lam).1 hd
  refine (P.mem_linearizedNullDirections_iff x lam d).2
    ⟨P.posTangentConeAt_subset_linearized x hkkt.1 hdiff
      (P.sequentialNullDirections_subset x lam hd), hne, ?_⟩
  intro i hi
  have hactive := P.positiveActiveInequalityIndices_subset x lam hi
  have hi' := (P.mem_activeInequalityIndices_iff x i).1 hactive
  have hi_diff := hdiff i
    ((Optimization.Constraints.mem_activeConstraintIndices_iff E I P.constraint x i).2
      (Or.inr hi'))
  have hcone : d ∈ posTangentConeAt {z : Fin n → ℝ | P.constraint i z = 0} x :=
    mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨v, t, ht, fun k ↦ hzero k i (Or.inr hi), hvlim, htlim⟩
  have hconst : HasFDerivWithinAt (P.constraint i) (0 : (Fin n → ℝ) →L[ℝ] ℝ)
      {z : Fin n → ℝ | P.constraint i z = 0} x :=
    (hasFDerivWithinAt_const (0 : ℝ) x {z : Fin n → ℝ | P.constraint i z = 0}).congr
      (fun _ hz ↦ hz) hi'.2
  rw [P.linearizedConstraintPairing_eq]
  simpa using
    hi_diff.hasFDerivAt.hasFDerivWithinAt.unique_on hconst (tangentConeAt_mono_field hcone)

/-- At a Euclidean KKT pair, the sum of multiplier-weighted constraints vanishes
at each step point of a null-direction witness. -/
theorem IsNullDirectionSeq.weightedConstraintSum_eq_zero
    {P : IndexedConstraintProblem ι (Fin n → ℝ) E I} {x d : Fin n → ℝ} {lam : ι → ℝ}
    {v : ℕ → Fin n → ℝ} {t : ℕ → ℝ}
    (h : P.IsNullDirectionSeq x lam d v t)
    (hkkt : P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam) :
    ∀ k, ∑ i : ι, lam i * P.constraint i (x + t k • v k) = 0 := by
  rcases h with ⟨_, _, hzero, _, _⟩
  intro k
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : i ∈ E ∪ I := by
    rw [P.cover]
    exact Set.mem_univ i
  rcases hi with heq | hineq
  · rw [hzero k i (Or.inl heq), mul_zero]
  · by_cases hpos : i ∈ P.positiveActiveInequalityIndices x lam
    · rw [hzero k i (Or.inr hpos), mul_zero]
    · have hlam : lam i = 0 := hkkt.multiplier_eq_zero_of_not_mem_positiveActive hineq hpos
      rw [hlam, zero_mul]

/-- A sequential null direction is equivalently a nonzero direction at a KKT pair
with feasible positive-step witnesses on which the full multiplier-weighted sum
vanishes. The same witnesses retain all equality and positive-multiplier active
inequality tightness conditions. -/
theorem mem_sequentialNullDirections_iff_exists_weighted_witness
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x d : Fin n → ℝ) (lam : ι → ℝ) :
    d ∈ P.sequentialNullDirections x lam ↔
      P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam ∧ d ≠ 0 ∧
        ∃ v : ℕ → Fin n → ℝ, ∃ t : ℕ → ℝ,
          P.IsNullDirectionSeq x lam d v t ∧
            (∀ k, ∑ i : ι, lam i * P.constraint i (x + t k • v k) = 0) := by
  rw [P.mem_sequentialNullDirections_iff_isSequentialNullDirectionAt x d lam]
  constructor
  · rintro ⟨hkkt, hd, v, t, hseq⟩
    exact ⟨hkkt, hd, v, t, hseq, hseq.weightedConstraintSum_eq_zero hkkt⟩
  · rintro ⟨hkkt, hd, v, t, hseq, _⟩
    exact ⟨hkkt, hd, v, t, hseq⟩

/-- Every sequential null direction belongs to the real tangent cone of the original
feasible set at the base point. -/
theorem sequentialNullDirections_subset_tangentConeAt
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (lam : ι → ℝ) :
    P.sequentialNullDirections x lam ⊆ tangentConeAt ℝ P.toMinimizationProblem.feasibleSet x :=
  fun _ hd ↦ tangentConeAt_mono_field (P.sequentialNullDirections_subset x lam hd)

/-- A nonzero direction with sequential null-direction evidence lies in the real tangent cone
of the original feasible set. -/
theorem IsSequentialNullDirectionAt.mem_tangentConeAt
    {P : IndexedConstraintProblem ι (Fin n → ℝ) E I}
    {x d : Fin n → ℝ} {lam : ι → ℝ} (h : P.IsSequentialNullDirectionAt x lam d) :
    d ∈ tangentConeAt ℝ P.toMinimizationProblem.feasibleSet x :=
  P.sequentialNullDirections_subset_tangentConeAt x lam
    ((P.mem_sequentialNullDirections_iff_isSequentialNullDirectionAt x d lam).2 h)

end ReasLib.IndexedConstraintProblem
