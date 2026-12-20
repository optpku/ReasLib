/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Matrix coordinates for consensus ADMM

The Euclidean constraint `x = y` becomes `I x - I y = 0` in the two-block
matrix model. At unit penalty each block objective adds the multiplier pairing
and half the squared norm of the consensus residual to its own objective.
For indicators of sets containing zero, the zero primal blocks and multiplier
satisfy the KKT conditions. Closed convex indicator sets also give closed proper
convex coordinate objectives.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ADMM

variable {d : ℕ}

namespace Problem

/-- Encode Euclidean consensus objectives as a two-block matrix ADMM problem
by pulling them back to coordinates and imposing `I x - I y = 0`. -/
noncomputable def ofConsensus (f g : EuclideanSpace ℝ (Fin d) → EReal) :
    Problem d d d :=
  ofData (fun x ↦ f (WithLp.toLp 2 x)) (fun y ↦ g (WithLp.toLp 2 y)) 1 (-1) 0

/-- At unit penalty, the first consensus block objective adds the multiplier
pairing and half the squared norm of the consensus residual to `f x`. -/
lemma ofConsensus_firstBlockObjective (f g : EuclideanSpace ℝ (Fin d) → EReal)
    (v y x : EuclideanSpace ℝ (Fin d)) :
    (ofConsensus f g).firstBlockObjective 1 v.ofLp y.ofLp x.ofLp =
      f x + ((inner ℝ v (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) := by
  have inner_eq_dot (a b : EuclideanSpace ℝ (Fin d)) :
      inner ℝ a b = dotProduct a.ofLp b.ofLp :=
    euclideanSpace_inner_eq_sum_mul a b
  simp only [firstBlockObjective_apply, ofConsensus, ofData, Matrix.one_mulVec,
    Matrix.neg_mulVec, sub_zero, ← sub_eq_add_neg, ← WithLp.ofLp_sub,
    WithLp.toLp_ofLp, ← inner_eq_dot, real_inner_self_eq_norm_sq]
  rw [EReal.coe_add, ← add_assoc]
  congr 2
  ring

/-- At unit penalty, the second consensus block objective adds the multiplier
pairing and half the squared norm of the consensus residual to `g y`. -/
lemma ofConsensus_secondBlockObjective (f g : EuclideanSpace ℝ (Fin d) → EReal)
    (v x y : EuclideanSpace ℝ (Fin d)) :
    (ofConsensus f g).secondBlockObjective 1 v.ofLp x.ofLp y.ofLp =
      g y + ((inner ℝ v (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) := by
  have inner_eq_dot (a b : EuclideanSpace ℝ (Fin d)) :
      inner ℝ a b = dotProduct a.ofLp b.ofLp :=
    euclideanSpace_inner_eq_sum_mul a b
  simp only [secondBlockObjective_apply, ofConsensus, ofData, Matrix.one_mulVec,
    Matrix.neg_mulVec, sub_zero, ← sub_eq_add_neg, ← WithLp.ofLp_sub,
    WithLp.toLp_ofLp, ← inner_eq_dot, real_inner_self_eq_norm_sq]
  rw [EReal.coe_add, ← add_assoc]
  congr 2
  ring

/-- If both indicator sets contain the origin, zero primal blocks and zero
multiplier satisfy the matrix consensus KKT conditions. -/
lemma ofConsensus_indicator_isKKT {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : 0 ∈ X) (hY : 0 ∈ Y) :
    (ofConsensus (extendedIndicator X) (extendedIndicator Y)).IsKKT 0 0 0 := by
  have stationary (Z : Set (EuclideanSpace ℝ (Fin d))) (hZ : 0 ∈ Z) :
      IsSubgradientAt (fun x : Fin d → ℝ ↦ extendedIndicator Z (WithLp.toLp 2 x)) 0 0 := by
    rw [isSubgradientAt_iff]
    refine ⟨0, ?_, ?_⟩
    · simpa using extendedIndicator_of_mem hZ
    · intro z
      by_cases hz : WithLp.toLp 2 z ∈ Z
      · simp [extendedIndicator_of_mem hZ, extendedIndicator_of_mem hz]
      · simp [extendedIndicator_of_mem hZ, extendedIndicator_of_not_mem hz]
  apply IsKKT.ofConditions
  · simpa [ofConsensus, ofData] using stationary X hX
  · simpa [ofConsensus, ofData] using stationary Y hY
  · simp [ofConsensus, ofData]

end Problem

/-- A closed convex set containing zero has a closed proper convex extended
indicator after changing from Euclidean vectors to coordinate functions. -/
lemma IsClosedProperConvex.consensusIndicator {X : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed X) (hconvex : Convex ℝ X) (hzero : 0 ∈ X) :
    IsClosedProperConvex (fun x : Fin d → ℝ ↦ extendedIndicator X (WithLp.toLp 2 x)) := by
  let coords := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have hepi : {p : (Fin d → ℝ) × ℝ |
      extendedIndicator X (WithLp.toLp 2 p.1) ≤ (p.2 : EReal)} =
      (coords ⁻¹' X) ×ˢ Set.Ici (0 : ℝ) := by
    ext p
    change p ∈ {p : (Fin d → ℝ) × ℝ |
        extendedIndicator (coords ⁻¹' X) p.1 ≤ (p.2 : EReal)} ↔ _
    rw [extendedIndicator_real_epigraph_set_eq]
  refine IsClosedProperConvex.ofEpigraph ?_ ?_ ?_ ?_
  · rw [hepi]
    exact (hconvex.linear_preimage coords.toLinearEquiv.toLinearMap).prod (convex_Ici 0)
  · rw [hepi]
    exact (hclosed.preimage coords.continuous).prod isClosed_Ici
  · intro x
    by_cases hx : WithLp.toLp 2 x ∈ X
    · simp [extendedIndicator_of_mem hx]
    · simp [extendedIndicator_of_not_mem hx]
  · refine ⟨0, ?_⟩
    simp [extendedIndicator_of_mem hzero]

end ADMM
