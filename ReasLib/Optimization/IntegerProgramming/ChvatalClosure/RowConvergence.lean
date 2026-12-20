/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace.Dimension
public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure.ExposedFace
public import ReasLib.Optimization.IntegerProgramming.IntegerHull.IntegralSystem
import ReasLib.Analysis.Convex.MatrixPolyhedron.RationalFace
import Mathlib.Tactic.Linarith

/-!
# Validity of integer hull rows after iterated Chvátal closure

The row convergence argument starts from an integral bound valid on a rational
polyhedron. If the bound is greater than the target integer hull bound, its
equality face has no integer point. Under the convergence hypothesis for
lower-dimensional rational polyhedra, the face disappears after finitely many
closure steps. The bound can then be reduced by one. Repeating the argument
makes each row of an integral presentation of the integer hull valid after
finitely many steps.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

open scoped Matrix

public section

namespace ChvatalClosure

variable {n : ℕ}

/-- If a row equality face at level `d` contains an integer point, then
that point already lies in `IntegerHull.hull P`. Hence if the hull-system row bound is `b < d`,
the pure-integer hull of that face is empty. -/
private theorem hull_face_eq_empty_of_bound_lt
    (P R : Set (Fin n → ℝ))
    {cInt : Fin n → ℤ}
    {b d : ℤ}
    (hR_subset : R ⊆ P)
    (hHull_valid :
      is_valid_inequality (IntegerHull.hull P) (fun j ↦ (cInt j : ℝ)) (b : ℝ))
    (hbd : b < d) :
    IntegerHull.hull (face_set R (fun j ↦ (cInt j : ℝ)) (d : ℝ)) = ∅ := by
  ext x
  constructor
  · intro hxHull
    have hPoints_nonempty :
        (IntegerHull.points (face_set R (fun j ↦ (cInt j : ℝ)) (d : ℝ))).Nonempty :=
      (IntegerHull.hull_nonempty_iff
        (face_set R (fun j ↦ (cInt j : ℝ)) (d : ℝ))).1 ⟨x, hxHull⟩
    rcases hPoints_nonempty with ⟨y, hyFace, hyInt⟩
    rcases (mem_face_set_iff.mp hyFace) with ⟨hyR, hyEq⟩
    have hyP : y ∈ P := hR_subset hyR
    have hyHullP : y ∈ IntegerHull.hull P := by
      exact subset_convexHull ℝ (IntegerHull.points P)
        ((IntegerHull.mem_points_iff).2 ⟨hyP, hyInt⟩)
    have hyLe : (fun j ↦ (cInt j : ℝ)) ⬝ᵥ y ≤ (b : ℝ) :=
      is_valid_inequality_iff.mp hHull_valid hyHullP
    have hlt : (b : ℝ) < (d : ℝ) := by
      exact_mod_cast hbd
    have : False := by
      linarith
    exact this.elim
  · intro hx
    exact False.elim hx

/-- If an integral inequality is valid on `R` with right-hand side
`b + k` and the equality face is empty, one Chvátal step lowers the bound to `b + (k - 1)`. -/
private theorem exists_iterate_valid_pred_of_empty_face
    (R : Set (Fin n → ℝ))
    (hR_rational : is_rational_polyhedron R)
    {c : Fin n → ℤ}
    {b : ℤ}
    {k : ℕ}
    (hk0 : k ≠ 0)
    (hvalidR :
      is_valid_inequality R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ))
    (hFace_empty :
      face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ) = ∅) :
    ∃ tStep : ℕ,
      is_valid_inequality
        ((ChvatalClosure.pureInteger^[tStep]) R)
        (fun j ↦ (c j : ℝ))
        ((b + ((k - 1 : ℕ) : ℤ)) : ℝ) := by
  have hvalidTight :=
    valid_pred_of_empty_face
      R
      hR_rational
      (cInt := c)
      (d := b + k)
      hvalidR
      hFace_empty
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hpred_int : (b + k : ℤ) - 1 = b + ((k - 1 : ℕ) : ℤ) := by
    omega
  -- The empty equality face gives the next rounded cut immediately.
  refine ⟨1, ?_⟩
  simpa [Function.iterate_succ_apply', hpred_int] using hvalidTight

/-- For a positive gap `k`, a nonempty equality face of `R ⊆ Q` at level `b + k`
eventually becomes empty if the integral row is nonconstant along the affine span of `Q`,
`b` is valid on its integer hull, and lower-dimensional rational polyhedra converge. -/
private theorem exists_iterate_empty_face_of_nonempty_face
    (d : ℕ)
    (ih :
      ∀ d' : ℕ, d' < d →
        ∀ Q : Set (Fin n → ℝ),
          is_rational_polyhedron Q →
          polyhedronDim Q = d' →
          ∃ T : ℕ, (ChvatalClosure.pureInteger^[T]) Q = IntegerHull.hull Q)
    (Q R : Set (Fin n → ℝ))
    (hQ_dim : polyhedronDim Q = d)
    (hR_rational : is_rational_polyhedron R)
    (hR_subset : R ⊆ Q)
    {c : Fin n → ℤ}
    {b : ℤ}
    {k : ℕ}
    (hk0 : k ≠ 0)
    (hHull_valid :
      is_valid_inequality (IntegerHull.hull Q) (fun j ↦ (c j : ℝ)) (b : ℝ))
    (hRow :
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ Q).direction ∧
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≠ 0)
    (hvalidR :
      is_valid_inequality R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ))
    (hF_nonempty :
      (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)).Nonempty) :
    ∃ tFace : ℕ,
      face_set ((ChvatalClosure.pureInteger^[tFace]) R)
        (fun j ↦ (c j : ℝ))
        ((b + k : ℤ) : ℝ) = ∅ := by
  have hF_rational :
      is_rational_polyhedron
        (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) :=
    is_rational_polyhedron.face_set_of_nonempty R hR_rational hvalidR hF_nonempty
  have hF_dim_lt :
      polyhedronDim (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) < d := by
    -- The nonorthogonal equality row makes the nonempty face strictly lower-dimensional.
    rw [← hQ_dim]
    exact polyhedronDim_face_set_lt_of_nonzero_direction Q R hR_subset hF_nonempty hRow
  obtain ⟨tFace, hIterFace⟩ :=
    ih
      (polyhedronDim (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)))
      hF_dim_lt
      (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ))
      hF_rational
      rfl
  have hBound_lt : b < b + k := by
    omega
  have hHullFace_empty :
      IntegerHull.hull
          (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) = ∅ :=
    hull_face_eq_empty_of_bound_lt Q R hR_subset hHull_valid hBound_lt
  have hF_exposed :
      IsExposed ℝ R (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) :=
    isExposed_face_set_of_valid_inequality hvalidR
  have hIterSubset : (ChvatalClosure.pureInteger^[tFace]) R ⊆ R :=
    ChvatalClosure.iterate_pureInteger_subset R tFace
  -- Commutation with exposed faces transports the empty face iterate back to the corresponding ambient face.
  refine ⟨tFace, ?_⟩
  calc
    face_set ((ChvatalClosure.pureInteger^[tFace]) R)
          (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ) =
        (ChvatalClosure.pureInteger^[tFace]) R ∩
          face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ) :=
      (inter_face_set_eq_of_subset hIterSubset).symm
    _ = (ChvatalClosure.pureInteger^[tFace])
          (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) :=
      (ChvatalClosure.iterate_pureInteger_eq_inter_of_isExposed
        R
        (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ))
        hR_rational
        hF_exposed
        tFace).symm
    _ = IntegerHull.hull
          (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) := hIterFace
    _ = ∅ := hHullFace_empty

/-- If the equality face at level `b + k` is nonempty, dimension descent
on that face yields a later iterate of `R` where the bound has dropped to `b + (k - 1)`. -/
private theorem exists_iterate_valid_pred_of_nonempty_face
    (d : ℕ)
    (ih :
      ∀ d' : ℕ, d' < d →
        ∀ Q : Set (Fin n → ℝ),
          is_rational_polyhedron Q →
          polyhedronDim Q = d' →
          ∃ T : ℕ, (ChvatalClosure.pureInteger^[T]) Q = IntegerHull.hull Q)
    (Q R : Set (Fin n → ℝ))
    (hQ_dim : polyhedronDim Q = d)
    (hR_rational : is_rational_polyhedron R)
    (hR_subset : R ⊆ Q)
    {c : Fin n → ℤ}
    {b : ℤ}
    {k : ℕ}
    (hk0 : k ≠ 0)
    (hHull_valid :
      is_valid_inequality (IntegerHull.hull Q) (fun j ↦ (c j : ℝ)) (b : ℝ))
    (hRow :
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ Q).direction ∧
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≠ 0)
    (hvalidR :
      is_valid_inequality R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ))
    (hF_nonempty :
      (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)).Nonempty) :
    ∃ tStep : ℕ,
      is_valid_inequality
        ((ChvatalClosure.pureInteger^[tStep]) R)
        (fun j ↦ (c j : ℝ))
        ((b + ((k - 1 : ℕ) : ℤ)) : ℝ) := by
  obtain ⟨tFace, hFaceEmptyLater⟩ :=
    exists_iterate_empty_face_of_nonempty_face
      d
      ih
      Q
      R
      hQ_dim
      hR_rational
      hR_subset
      hk0
      hHull_valid
      hRow
      hvalidR
      hF_nonempty
  have hIterSubset :
      (ChvatalClosure.pureInteger^[tFace]) R ⊆ R :=
    ChvatalClosure.iterate_pureInteger_subset R tFace
  have hvalidRestrict :
      is_valid_inequality
        ((ChvatalClosure.pureInteger^[tFace]) R)
        (fun j ↦ (c j : ℝ))
        ((b + k : ℤ) : ℝ) :=
    hvalidR.mono hIterSubset
  have hstrict :=
    valid_pred_of_empty_face
      ((ChvatalClosure.pureInteger^[tFace]) R)
      (ChvatalClosure.isRationalPolyhedron_iterate_pureInteger R hR_rational tFace)
      (cInt := c)
      (d := b + k)
      hvalidRestrict
      hFaceEmptyLater
  have hpred_int : (b + k : ℤ) - 1 = b + ((k - 1 : ℕ) : ℤ) := by
    omega
  refine ⟨tFace + 1, ?_⟩
  simpa [Function.iterate_succ_apply', hpred_int] using hstrict

/-- When lower-dimensional rational polyhedra converge, a valid integral bound `b + k`
on `R ⊆ Q` drops to `b + (k - 1)` on some iterate for each positive gap `k`,
provided the row varies on the affine span of `Q` and `b` is valid on its integer hull. -/
private theorem exists_iterate_valid_pred
    (d : ℕ)
    (ih :
      ∀ d' : ℕ, d' < d →
        ∀ Q : Set (Fin n → ℝ),
          is_rational_polyhedron Q →
          polyhedronDim Q = d' →
          ∃ T : ℕ, (ChvatalClosure.pureInteger^[T]) Q = IntegerHull.hull Q)
    (Q R : Set (Fin n → ℝ))
    (hQ_dim : polyhedronDim Q = d)
    (hR_rational : is_rational_polyhedron R)
    (hR_subset : R ⊆ Q)
    {c : Fin n → ℤ}
    {b : ℤ}
    {k : ℕ}
    (hk0 : k ≠ 0)
    (hHull_valid :
      is_valid_inequality (IntegerHull.hull Q) (fun j ↦ (c j : ℝ)) (b : ℝ))
    (hRow :
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ Q).direction ∧
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≠ 0)
    (hvalidR :
      is_valid_inequality R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)) :
    ∃ tStep : ℕ,
      is_valid_inequality
        ((ChvatalClosure.pureInteger^[tStep]) R)
        (fun j ↦ (c j : ℝ))
        ((b + ((k - 1 : ℕ) : ℤ)) : ℝ) := by
  by_cases hFace_empty :
      face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ) = ∅
  · -- The empty-face branch is exactly the one-step Chvátal tightening.
    exact
      exists_iterate_valid_pred_of_empty_face
        R
        hR_rational
        hk0
        hvalidR
        hFace_empty
  · have hF_nonempty :
        (face_set R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hFace_empty
    -- Otherwise descend to the smaller-dimensional equality face and transport back.
    exact
      exists_iterate_valid_pred_of_nonempty_face
        d
        ih
        Q
        R
        hQ_dim
        hR_rational
        hR_subset
        hk0
        hHull_valid
        hRow
        hvalidR
        hF_nonempty

/-- Suppose all rational polyhedra of dimension below `d` reach their integer hull.
For rational `R ⊆ Q` with `Q` rational of dimension `d`, a valid integral row bound
`b + k` on `R` eventually drops to `b`, provided `b` is valid on the integer hull of `Q`
and the row is nonconstant along the affine span of `Q`. -/
theorem exists_iterate_valid_of_face_descent
    (d : ℕ)
    (ih :
      ∀ d' : ℕ, d' < d →
        ∀ Q : Set (Fin n → ℝ),
          is_rational_polyhedron Q →
          polyhedronDim Q = d' →
          ∃ T : ℕ, (ChvatalClosure.pureInteger^[T]) Q = IntegerHull.hull Q)
    (Q : Set (Fin n → ℝ))
    (_hQ_rational : is_rational_polyhedron Q)
    (hQ_dim : polyhedronDim Q = d)
    {c : Fin n → ℤ}
    {b : ℤ}
    (hHull_valid :
      is_valid_inequality (IntegerHull.hull Q) (fun j ↦ (c j : ℝ)) (b : ℝ))
    (hRow :
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ Q).direction ∧
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≠ 0) :
    ∀ k : ℕ,
      ∀ R : Set (Fin n → ℝ),
        is_rational_polyhedron R →
        R ⊆ Q →
        is_valid_inequality R (fun j ↦ (c j : ℝ)) ((b + k : ℤ) : ℝ) →
        ∃ t : ℕ,
          is_valid_inequality
            ((ChvatalClosure.pureInteger^[t]) R)
            (fun j ↦ (c j : ℝ))
            (b : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
      intro R hR_rational hR_subset hvalidR
      by_cases hk0 : k = 0
      · refine ⟨0, ?_⟩
        simpa [hk0] using hvalidR
      · have hkNe : k ≠ 0 := hk0
        -- Apply one descent step, then recurse on the smaller gap.
        obtain ⟨tStep, hStep⟩ :=
          exists_iterate_valid_pred
            d
            ih
            Q
            R
            hQ_dim
            hR_rational
            hR_subset
            hkNe
            hHull_valid
            hRow
            hvalidR
        have hkPred : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hkNe) Nat.one_pos
        have hStepRational :
            is_rational_polyhedron ((ChvatalClosure.pureInteger^[tStep]) R) :=
          ChvatalClosure.isRationalPolyhedron_iterate_pureInteger R hR_rational tStep
        have hStepSubset :
            (ChvatalClosure.pureInteger^[tStep]) R ⊆ Q := by
          intro x hx
          exact hR_subset (ChvatalClosure.iterate_pureInteger_subset R tStep hx)
        have hStepValid :
            is_valid_inequality
              ((ChvatalClosure.pureInteger^[tStep]) R)
              (fun j ↦ (c j : ℝ))
              ((b + (k - 1 : ℕ) : ℤ) : ℝ) := by
          simpa using hStep
        obtain ⟨t, ht⟩ :=
          ihk (k - 1) hkPred ((ChvatalClosure.pureInteger^[tStep]) R) hStepRational hStepSubset
            hStepValid
        refine ⟨t + tStep, ?_⟩
        simpa [Function.iterate_add_apply] using ht

/-- If all lower-dimensional rational polyhedra reach their integer hull, every row of an
integral hull description of a rational polyhedron `Q` becomes valid on some pure-integer
Chvátal iterate of `Q`. The iterate can depend on the row. -/
theorem exists_iterate_valid_integral_hull_row
    (d : ℕ)
    (ih :
      ∀ d' : ℕ, d' < d →
        ∀ Q : Set (Fin n → ℝ),
          is_rational_polyhedron Q →
          polyhedronDim Q = d' →
          ∃ T : ℕ, (ChvatalClosure.pureInteger^[T]) Q = IntegerHull.hull Q)
    (Q : Set (Fin n → ℝ))
    (hQ_rational : is_rational_polyhedron Q)
    (hQ_dim : polyhedronDim Q = d)
    {m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ}
    (hSystem : IntegerHull.IsIntegralSystem Q A b) :
    ∀ i : Fin m,
      ∃ t : ℕ,
        is_valid_inequality
          ((ChvatalClosure.pureInteger^[t]) Q)
          (fun j ↦ (A i j : ℝ))
          ((b i : ℤ) : ℝ) := by
  intro i
  let c : Fin n → ℤ := A i
  have hHull_valid :
      is_valid_inequality
        (IntegerHull.hull Q)
        (fun j ↦ (c j : ℝ))
        ((b i : ℤ) : ℝ) := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hxHull :
        x ∈
          primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun j ↦ (b j : ℝ)) ∩
            (affineSpan ℝ Q : Set (Fin n → ℝ)) := by
      simpa [hSystem.hull_eq] using! hx
    have hxPoly :
        x ∈ primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun j ↦ (b j : ℝ)) := by
      exact hxHull.1
    exact ((mem_primal_feasible_region_iff _ _ _).mp hxPoly) i
  rcases hSystem.row_valid i with ⟨δ, hδvalid⟩
  by_cases hceil_le : Int.ceil δ ≤ b i
  · refine ⟨0, is_valid_inequality_iff.mpr ?_⟩
    intro x hx
    have hxδ : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := is_valid_inequality_iff.mp hδvalid hx
    have hδ_le : δ ≤ ((b i : ℤ) : ℝ) := by
      have hceilCast : (Int.ceil δ : ℝ) ≤ (b i : ℝ) := by
        exact_mod_cast hceil_le
      exact le_trans (Int.le_ceil δ) hceilCast
    linarith
  · have hk_pos :
        0 ≤ Int.ceil δ - b i := by
      omega
    let k0 : ℕ := Int.toNat (Int.ceil δ - b i)
    have hk0_eq : (b i : ℤ) + k0 = Int.ceil δ := by
      have hEq : b i + (Int.ceil δ - b i) = Int.ceil δ := by ring
      unfold k0
      rw [Int.toNat_of_nonneg hk_pos]
      exact hEq
    have hvalid0 :
        is_valid_inequality
          Q
          (fun j ↦ (c j : ℝ))
          ((b i + k0 : ℤ) : ℝ) := by
      apply is_valid_inequality_iff.mpr
      intro x hx
      have hxδ : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ δ := is_valid_inequality_iff.mp hδvalid hx
      have hδceil : δ ≤ Int.ceil δ := Int.le_ceil δ
      have hceil_eq : (((b i + k0 : ℤ)) : ℝ) = (Int.ceil δ : ℝ) := by
        exact_mod_cast hk0_eq
      linarith
    exact
      exists_iterate_valid_of_face_descent
        d ih Q hQ_rational hQ_dim hHull_valid (hSystem.row_not_orthogonal i) k0 Q hQ_rational
        (subset_rfl) hvalid0

end ChvatalClosure
