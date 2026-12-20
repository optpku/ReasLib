/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure.IntegerHull
public import ReasLib.Optimization.IntegerProgramming.IterationRank
import ReasLib.Optimization.IntegerProgramming.ChvatalClosure.RowConvergence
import ReasLib.Optimization.IntegerProgramming.RationalLinearSystem
import ReasLib.Optimization.LinearProgramming.AffineHull
import Mathlib.Order.Iterate
import Mathlib.Tactic.Choose

/-!
# Finite convergence of the Chvátal closure

Repeated pure-integer Chvátal closure reaches the integer hull of a rational
polyhedron in finitely many steps, so its Chvátal rank exists. The argument
uses a finite inequality description of the integer hull and combines the
iteration bounds for its individual rows. If a nonempty rational polyhedron's
affine span contains no integer point, a single closure step gives the empty set.
-/

open scoped Matrix

public section

namespace ChvatalClosure

variable {n : ℕ}

/-- If the affine span of a nonempty rational polyhedron `P` contains no integer point,
one pure-integer Chvátal closure step yields the empty set. -/
theorem pureInteger_eq_empty_of_no_affine_integer_point
    (P : Set (Fin n → ℝ))
    (_hP_nonempty : P.Nonempty)
    (hP_rational : is_rational_polyhedron P)
    (h_no_affine_integer :
      ¬ ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ integerVectors n).Nonempty) :
    pureInteger P = ∅ := by
  classical
  obtain ⟨m, A, b, hP_eq⟩ := is_rational_polyhedron_iff.mp hP_rational
  let B : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
  let br : Fin m → ℝ := fun i ↦ (b i : ℝ)
  change P = primal_feasible_region B br at hP_eq
  let Rows := {i : Fin m // i ∈ implicit_equality_indices B br}
  let e : Fin (Fintype.card Rows) ≃ Rows := (Fintype.equivFin Rows).symm
  let AeqQ : Matrix (Fin (Fintype.card Rows)) (Fin n) ℚ := Matrix.of fun i j ↦ A (e i).1 j
  let beqQ : Fin (Fintype.card Rows) → ℚ := fun i ↦ b (e i).1
  have h_no_integer_solution : ¬ RationalLinearSystem.hasIntegerSolution AeqQ beqQ := by
    intro hHas
    obtain ⟨xInt, hxQ⟩ := (RationalLinearSystem.hasIntegerSolution_iff AeqQ beqQ).mp hHas
    have hcast :
        (Rat.castHom ℝ : ℚ → ℝ) ∘ (fun j ↦ (xInt j : ℚ)) =
          (fun j ↦ (xInt j : ℝ)) := by
      funext j
      exact map_intCast (Rat.castHom ℝ) (xInt j)
    have hxReal :
        (AeqQ.map (Rat.castHom ℝ)) *ᵥ (fun j ↦ (xInt j : ℝ)) =
          fun i ↦ (beqQ i : ℝ) := by
      funext i
      rw [← hcast, ← RingHom.map_mulVec]
      exact congrArg (Rat.castHom ℝ) (congrFun hxQ i)
    have hxEq :
        implicit_equality_matrix B br *ᵥ (fun j ↦ (xInt j : ℝ)) =
          implicit_equality_rhs B br := by
      funext i
      rw [implicit_equality_mulVec_apply, implicit_equality_rhs_apply]
      simpa [AeqQ, beqQ, B, br, Matrix.mulVec, dotProduct] using congrFun hxReal (e.symm i)
    have hxAff : (fun j ↦ (xInt j : ℝ)) ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) := by
      rw [hP_eq]
      exact (LinearProgramming.affineSpan_primal_eq_implicit_eq_set B br).symm.subset hxEq
    exact h_no_affine_integer
      ⟨_, hxAff, mem_integerVectors_iff.mpr ⟨xInt, rfl⟩⟩
  obtain ⟨u, hu_int, hu_rhs_nonint⟩ :=
    (RationalLinearSystem.integerFarkasLemma AeqQ beqQ).mp h_no_integer_solution
  obtain ⟨c, hc⟩ := mem_integerVectors_iff.mp hu_int
  -- The multiplier gives a single integral row with constant value on the polyhedron.
  have hvalue_eq :
      ∀ x ∈ P, (fun j ↦ (c j : ℝ)) ⬝ᵥ x = u ⬝ᵥ (fun i ↦ (beqQ i : ℝ)) := by
    intro x hxP
    rw [hP_eq] at hxP
    have hxEq : implicit_equality_matrix B br *ᵥ x = implicit_equality_rhs B br :=
      (LinearProgramming.affineSpan_primal_eq_implicit_eq_set B br).subset
        (subset_affineSpan ℝ (primal_feasible_region B br) hxP)
    have hxReindexed :
        (AeqQ.map (Rat.castHom ℝ)) *ᵥ x = fun i ↦ (beqQ i : ℝ) := by
      funext i
      have hi := congrFun hxEq (e i)
      rw [implicit_equality_mulVec_apply, implicit_equality_rhs_apply] at hi
      simpa [AeqQ, beqQ, B, br, Matrix.mulVec, dotProduct] using hi
    change u ᵥ* (AeqQ.map (Rat.castHom ℝ)) = (fun j ↦ (c j : ℝ)) at hc
    rw [← hc, ← Matrix.dotProduct_mulVec, hxReindexed]
  have hvalid :
      is_valid_inequality P (fun j ↦ (c j : ℝ)) (u ⬝ᵥ (fun i ↦ (beqQ i : ℝ))) := by
    apply is_valid_inequality_iff.mpr
    intro x hxP
    exact le_of_eq (hvalue_eq x hxP)
  have hfloor_lt :
      (Int.floor (u ⬝ᵥ (fun i ↦ (beqQ i : ℝ))) : ℝ) < u ⬝ᵥ (fun i ↦ (beqQ i : ℝ)) :=
    Int.floor_lt_self_iff.mpr hu_rhs_nonint
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  obtain ⟨hxP, hxCuts⟩ := mem_pureInteger_iff.mp hx
  have hxCut := hxCuts c _ hvalid
  rw [hvalue_eq x hxP] at hxCut
  exact (not_le_of_gt hfloor_lt) hxCut

/-- Membership in a later pure-integer Chvátal iterate implies membership in an earlier one. -/
private theorem mem_iterate_pureInteger_of_le
    (Q : Set (Fin n → ℝ)) {s t : ℕ} (hst : s ≤ t) {x : Fin n → ℝ}
    (hx : x ∈ (pureInteger^[t]) Q) :
    x ∈ (pureInteger^[s]) Q :=
  (Function.antitone_iterate_of_le_id (f := pureInteger) pureInteger_subset hst Q) hx

/-- If each row of an integral hull description of `Q` becomes valid on some pure-integer
Chvátal iterate, one common iterate is contained in the integer hull. -/
private theorem exists_iterate_subset_integerHull_of_rowwise
    (Q : Set (Fin n → ℝ))
    {m : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hSystem : IntegerHull.IsIntegralSystem Q A b)
    (hRowWitness :
      ∀ i : Fin m, ∃ t : ℕ,
        is_valid_inequality ((pureInteger^[t]) Q) (fun j ↦ (A i j : ℝ)) (b i : ℝ)) :
    ∃ T : ℕ, (pureInteger^[T]) Q ⊆ IntegerHull.hull Q := by
  classical
  choose rowTime hrowValid using hRowWitness
  let T : ℕ := Finset.univ.sup rowTime
  refine ⟨T, ?_⟩
  intro x hx
  rw [hSystem.hull_eq]
  refine ⟨?_, subset_affineSpan ℝ Q (iterate_pureInteger_subset Q T hx)⟩
  rw [mem_primal_feasible_region_iff]
  intro i
  have hi_le : rowTime i ≤ T := Finset.le_sup (Finset.mem_univ i)
  have hxEarlier := mem_iterate_pureInteger_of_le Q hi_le hx
  exact is_valid_inequality_iff.mp (hrowValid i) hxEarlier

/-- Every rational polyhedron `P` reaches its integer hull after finitely many pure-integer
Chvátal closure steps, with index zero allowed. -/
theorem exists_iterate_eq_integer_hull
    (P : Set (Fin n → ℝ)) (hP_rational : is_rational_polyhedron P) :
    ∃ T : ℕ, (pureInteger^[T]) P = IntegerHull.hull P := by
  classical
  have hDimInd :
      ∀ d : ℕ, ∀ Q : Set (Fin n → ℝ),
        is_rational_polyhedron Q →
        polyhedronDim Q = d →
        ∃ T : ℕ, (pureInteger^[T]) Q = IntegerHull.hull Q := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro Q hQ_rational hQ_dim
        by_cases hQ_empty : Q = ∅
        · refine ⟨0, ?_⟩
          rw [hQ_empty, IntegerHull.hull_eq_convexHull]
          simp
        · have hQ_nonempty : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr hQ_empty
          by_cases h_affine_integer :
              ((affineSpan ℝ Q : Set (Fin n → ℝ)) ∩ integerVectors n).Nonempty
          · obtain ⟨m, A, b, hSystem⟩ :=
              IntegerHull.exists_integral_system Q hQ_nonempty hQ_rational h_affine_integer
            have hRowWitness :=
              exists_iterate_valid_integral_hull_row d ih Q hQ_rational hQ_dim hSystem
            obtain ⟨T, hSubsetHull⟩ :=
              exists_iterate_subset_integerHull_of_rowwise Q hSystem hRowWitness
            exact ⟨T, hSubsetHull.antisymm (integerHull_subset_iterate_pureInteger Q hQ_rational T)⟩
          · have hClosureEmpty :=
              pureInteger_eq_empty_of_no_affine_integer_point
                Q hQ_nonempty hQ_rational h_affine_integer
            have hHullEmpty :=
              IntegerHull.hull_eq_empty_of_no_affine_integer_point Q h_affine_integer
            exact ⟨1, by simpa [Function.iterate_succ_apply', hHullEmpty] using hClosureEmpty⟩
  exact hDimInd (polyhedronDim P) P hP_rational rfl

/-- Every rational polyhedron `P` reaches its integer hull at a positive iterate of the
pure-integer Chvátal closure. -/
theorem exists_positive_iterate_eq_integer_hull
    (P : Set (Fin n → ℝ)) (hP_rational : is_rational_polyhedron P) :
    ∃ t : ℕ, 0 < t ∧ (pureInteger^[t]) P = IntegerHull.hull P := by
  obtain ⟨T, hT⟩ := exists_iterate_eq_integer_hull P hP_rational
  refine ⟨T + 1, Nat.succ_pos _, ?_⟩
  rw [Function.iterate_succ_apply', hT, pureInteger_integerHull_eq]

/-- A rational polyhedron `P` has a least pure-integer Chvátal iterate that equals its integer
hull. The least index can be zero. -/
theorem exists_rank_of_rational_polyhedron
    (P : Set (Fin n → ℝ)) (hP_rational : is_rational_polyhedron P) :
    ∃ t : ℕ, IterationRank.IsPolyhedronRank pureInteger P t := by
  obtain ⟨t, _, ht⟩ := exists_positive_iterate_eq_integer_hull P hP_rational
  exact IterationRank.exists_polyhedron_rank_of_attainment ⟨t, ht⟩

end ChvatalClosure
