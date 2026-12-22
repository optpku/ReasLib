/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Analysis.Convex.StandardSimplex
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Analysis.Convex.Polyhedral
public import Mathlib.Data.Set.Card
import ReasLib.Analysis.Convex.CrossPolytopeGeometry
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Facet growth under a single split

This module constructs polyhedra with `m` rows and a split for each member of the
family. For `m = 2r + 2`, a selector split on an affine copy of a cross-polytope
produces a hull with at least `2^r` facets. Consequently, no constant multiple
of the input row count bounds the number of split-hull facets uniformly.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

namespace SplitFacetGrowth

open scoped BigOperators Matrix

/-- Every member `P m` of the family has an `m`-constraint matrix
presentation. -/
@[expose] def HasRowCountPresentations
    (d : ℕ → ℕ)
    (P : ∀ m : ℕ, Set (Fin (d m) → ℝ)) : Prop :=
  ∀ m : ℕ, ∃ A : Matrix (Fin m) (Fin (d m)) ℝ, ∃ b : Fin m → ℝ,
    P m = primal_feasible_region A b

/-- For each `m`, the two branches `Pi1 m` and `Pi2 m` come from the same nonzero integral
split on `P m` supported on the designated coordinates `I m`. -/
@[expose] def IsSplitFamily
    (d : ℕ → ℕ)
    (I : ∀ m : ℕ, Finset (Fin (d m)))
    (P Pi1 Pi2 : ∀ m : ℕ, Set (Fin (d m) → ℝ)) : Prop :=
  ∀ m : ℕ, ∃ s : Split (I m),
    Pi1 m = split_branch_lower (P m) s.π s.π0 ∧
      Pi2 m = split_branch_upper (P m) s.π s.π0

/-- For each natural coefficient `C`, some index `m` has more than `C * m` facets in
the convex hull of the two branches at that index. -/
@[expose] def HasSuperlinearFacetGrowth
    (d : ℕ → ℕ)
    (Pi1 Pi2 : ∀ m : ℕ, Set (Fin (d m) → ℝ)) : Prop :=
  ∀ C : ℕ, ∃ m : ℕ,
    (C * m : ℕ∞) <
      {F : Set (Fin (d m) → ℝ) | IsFacetOf (convexHull ℝ (Pi1 m ∪ Pi2 m)) F}.encard

/-- The scalar used to shrink the octahedron is nonzero. -/
private lemma realHalf_ne_zero : (1 / 2 : ℝ) ≠ 0 := by
  -- This keeps the inverse needed by the affine equivalence out of its definition body.
  norm_num

/-- The unit corresponding to multiplication by `1 / 2`. -/
private noncomputable def realHalfUnit : ℝˣ :=
  Units.mk0 (1 / 2 : ℝ) realHalf_ne_zero

/-- Shrink by `1 / 2` and then translate by `a`. -/
private noncomputable def shiftedHalfAffineEquiv
    {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (a : E) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.homothetyUnitsMulHom (0 : E) realHalfUnit).trans
    (AffineEquiv.constVAdd ℝ E a)

/-- The shifted half-scale equivalence has its expected point formula. -/
@[simp] private lemma shiftedHalfAffineEquiv_apply
    {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (a x : E) :
    shiftedHalfAffineEquiv a x = a + (1 / 2 : ℝ) • x := by
  -- Evaluate the homothety first and the translation second.
  simp [shiftedHalfAffineEquiv, realHalfUnit, AffineMap.homothety_apply]

/-- The Cayley translation anchor has total coordinate sum `1 / 2`. -/
private noncomputable def cayleyAnchor (r : ℕ) [NeZero r] : Fin r → ℝ :=
  Pi.single 0 (1 / 2 : ℝ)

/-- Summing the Cayley anchor leaves exactly half a unit. -/
private lemma sum_cayleyAnchor (r : ℕ) [NeZero r] :
    ∑ i : Fin r, cayleyAnchor r i = (1 / 2 : ℝ) := by
  -- Only coordinate `0` of the anchor is nonzero.
  simp [cayleyAnchor]

/-- The low-constraint precursor joining the two translated simplex
slices of the octahedron. -/
private noncomputable def cayleySplitPrecursor (r : ℕ) [NeZero r] : Set (Fin r → ℝ) :=
  {x |
    0 ≤ ∑ i : Fin r, x i ∧
      (∑ i : Fin r, x i) ≤ 1 ∧
      ∀ i : Fin r,
        (1 / 2 : ℝ) * (∑ j : Fin r, x j) - x i ≤
            (1 / 2 : ℝ) - cayleyAnchor r i ∧
          x i - (1 / 2 : ℝ) * (∑ j : Fin r, x j) ≤ cayleyAnchor r i}

/-- The row carrying the lower inequality for coordinate `i`. -/
private def cayleyLowerRow (r : ℕ) (i : Fin r) : Fin (2 * r + 2) :=
  ⟨i, by omega⟩

/-- The row carrying the upper inequality for coordinate `i`. -/
private def cayleyUpperRow (r : ℕ) (i : Fin r) : Fin (2 * r + 2) :=
  ⟨r + i, by omega⟩

/-- The row imposing nonnegativity of the coordinate sum. -/
private def cayleySumLowerRow (r : ℕ) : Fin (2 * r + 2) :=
  ⟨2 * r, by omega⟩

/-- The row imposing that the coordinate sum is at most one. -/
private def cayleySumUpperRow (r : ℕ) : Fin (2 * r + 2) :=
  ⟨2 * r + 1, by omega⟩

/-- The `2r+2` matrix presenting the Cayley precursor. -/
private noncomputable def cayleyConstraintMatrix (r : ℕ) [NeZero r] :
    Matrix (Fin (2 * r + 2)) (Fin r) ℝ :=
  fun k ↦
    if hkLower : k.1 < r then
      (fun _ ↦ (1 / 2 : ℝ)) - Pi.single ⟨k.1, hkLower⟩ 1
    else if hkUpper : k.1 < 2 * r then
      Pi.single ⟨k.1 - r, by omega⟩ 1 - (fun _ ↦ (1 / 2 : ℝ))
    else if k.1 = 2 * r then
      -1
    else
      1

/-- The right-hand side paired with `cayleyConstraintMatrix`. -/
private noncomputable def cayleyConstraintRhs (r : ℕ) [NeZero r] : Fin (2 * r + 2) → ℝ :=
  fun k ↦
    if hkLower : k.1 < r then
      (1 / 2 : ℝ) - cayleyAnchor r ⟨k.1, hkLower⟩
    else if hkUpper : k.1 < 2 * r then
      cayleyAnchor r ⟨k.1 - r, by omega⟩
    else if k.1 = 2 * r then
      0
    else
      1

/-- Evaluation of a lower coordinate row. -/
private lemma cayleyConstraintMatrix_lowerRow
    (r : ℕ) [NeZero r] (i : Fin r) (x : Fin r → ℝ) :
    (cayleyConstraintMatrix r *ᵥ x) (cayleyLowerRow r i) =
      (1 / 2 : ℝ) * (∑ j : Fin r, x j) - x i := by
  -- Expand just this row; the single-coordinate dot product supplies `x i`.
  simp only [cayleyConstraintMatrix, cayleyLowerRow, Matrix.mulVec, dotProduct,
    Fin.is_lt, ↓reduceDIte]
  simp_rw [Pi.sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [Pi.single_apply, ← Finset.mul_sum]

/-- Evaluation of an upper coordinate row. -/
private lemma cayleyConstraintMatrix_upperRow
    (r : ℕ) [NeZero r] (i : Fin r) (x : Fin r → ℝ) :
    (cayleyConstraintMatrix r *ᵥ x) (cayleyUpperRow r i) =
      x i - (1 / 2 : ℝ) * (∑ j : Fin r, x j) := by
  -- Expand the second coordinate block and normalize its shifted row index.
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬r + i.1 < r := by omega
  have hupper : r + i.1 < 2 * r := by omega
  simp only [cayleyConstraintMatrix, cayleyUpperRow, Matrix.mulVec, dotProduct,
    hnotLower, hupper, ↓reduceDIte]
  simp_rw [Pi.sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hindex : (⟨r + i.1 - r, by omega⟩ : Fin r) = i := by
    apply Fin.ext
    exact Nat.add_sub_cancel_left r i.1
  rw [hindex]
  simp [Pi.single_apply, ← Finset.mul_sum]

/-- Evaluation of the lower coordinate-sum row. -/
private lemma cayleyConstraintMatrix_sumLowerRow
    (r : ℕ) [NeZero r] (x : Fin r → ℝ) :
    (cayleyConstraintMatrix r *ᵥ x) (cayleySumLowerRow r) =
      -(∑ j : Fin r, x j) := by
  -- The penultimate row has coefficient `-1` in every coordinate.
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬2 * r < r := by omega
  simp [cayleyConstraintMatrix, cayleySumLowerRow, Matrix.mulVec, dotProduct,
    hnotLower, Finset.sum_neg_distrib]

/-- Evaluation of the upper coordinate-sum row. -/
private lemma cayleyConstraintMatrix_sumUpperRow
    (r : ℕ) [NeZero r] (x : Fin r → ℝ) :
    (cayleyConstraintMatrix r *ᵥ x) (cayleySumUpperRow r) =
      ∑ j : Fin r, x j := by
  -- The final row has coefficient `1` in every coordinate.
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬2 * r + 1 < r := by omega
  have hnotUpper : ¬2 * r + 1 < 2 * r := by omega
  simp [cayleyConstraintMatrix, cayleySumUpperRow, Matrix.mulVec, dotProduct,
    hnotLower, hnotUpper]

/-- Evaluation of the lower row right-hand side. -/
private lemma cayleyConstraintRhs_lowerRow
    (r : ℕ) [NeZero r] (i : Fin r) :
    cayleyConstraintRhs r (cayleyLowerRow r i) =
      (1 / 2 : ℝ) - cayleyAnchor r i := by
  simp [cayleyConstraintRhs, cayleyLowerRow]

/-- Evaluation of the upper row right-hand side. -/
private lemma cayleyConstraintRhs_upperRow
    (r : ℕ) [NeZero r] (i : Fin r) :
    cayleyConstraintRhs r (cayleyUpperRow r i) = cayleyAnchor r i := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬r + i.1 < r := by omega
  have hupper : r + i.1 < 2 * r := by omega
  simp [cayleyConstraintRhs, cayleyUpperRow, hnotLower, hupper]

/-- Evaluation of the lower sum-row right-hand side. -/
private lemma cayleyConstraintRhs_sumLowerRow
    (r : ℕ) [NeZero r] :
    cayleyConstraintRhs r (cayleySumLowerRow r) = 0 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬2 * r < r := by omega
  simp [cayleyConstraintRhs, cayleySumLowerRow, hnotLower]

/-- Evaluation of the upper sum-row right-hand side. -/
private lemma cayleyConstraintRhs_sumUpperRow
    (r : ℕ) [NeZero r] :
    cayleyConstraintRhs r (cayleySumUpperRow r) = 1 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hnotLower : ¬2 * r + 1 < r := by omega
  have hnotUpper : ¬2 * r + 1 < 2 * r := by omega
  simp [cayleyConstraintRhs, cayleySumUpperRow, hnotLower, hnotUpper]

/-- The explicit matrix has exactly the Cayley precursor as its
polyhedron. -/
private lemma cayleySplitPrecursor_eq_polyhedron (r : ℕ) [NeZero r] :
    cayleySplitPrecursor r =
      primal_feasible_region (cayleyConstraintMatrix r) (cayleyConstraintRhs r) := by
  ext x
  rw [mem_primal_feasible_region_iff]
  constructor
  · intro hx k
    by_cases hkLower : k.1 < r
    · let i : Fin r := ⟨k.1, hkLower⟩
      have hk : k = cayleyLowerRow r i := by
        apply Fin.ext
        rfl
      rw [hk, cayleyConstraintMatrix_lowerRow, cayleyConstraintRhs_lowerRow]
      exact (hx.2.2 i).1
    · by_cases hkUpper : k.1 < 2 * r
      · let i : Fin r := ⟨k.1 - r, by omega⟩
        have hk : k = cayleyUpperRow r i := by
          apply Fin.ext
          dsimp [cayleyUpperRow, i]
          omega
        rw [hk, cayleyConstraintMatrix_upperRow, cayleyConstraintRhs_upperRow]
        exact (hx.2.2 i).2
      · by_cases hkSum : k.1 = 2 * r
        · have hk : k = cayleySumLowerRow r := by
            apply Fin.ext
            simpa [cayleySumLowerRow]
          rw [hk, cayleyConstraintMatrix_sumLowerRow, cayleyConstraintRhs_sumLowerRow]
          linarith [hx.1]
        · have hk : k = cayleySumUpperRow r := by
            apply Fin.ext
            dsimp [cayleySumUpperRow]
            omega
          rw [hk, cayleyConstraintMatrix_sumUpperRow, cayleyConstraintRhs_sumUpperRow]
          exact hx.2.1
  · intro hx
    have hsumLower := hx (cayleySumLowerRow r)
    have hsumUpper := hx (cayleySumUpperRow r)
    rw [cayleyConstraintMatrix_sumLowerRow] at hsumLower
    rw [cayleyConstraintMatrix_sumUpperRow] at hsumUpper
    rw [cayleyConstraintRhs_sumLowerRow] at hsumLower
    rw [cayleyConstraintRhs_sumUpperRow] at hsumUpper
    refine ⟨by linarith, hsumUpper, ?_⟩
    intro i
    have hlower := hx (cayleyLowerRow r i)
    have hupper := hx (cayleyUpperRow r i)
    rw [cayleyConstraintMatrix_lowerRow] at hlower
    rw [cayleyConstraintMatrix_upperRow] at hupper
    rw [cayleyConstraintRhs_lowerRow] at hlower
    rw [cayleyConstraintRhs_upperRow] at hupper
    exact ⟨hlower, hupper⟩

/-- The selector split sums all Cayley coordinates. -/
private def cayleySplitCoeffs (r : ℕ) : Fin r → ℤ :=
  fun _ ↦ 1

/-- The all-ones selector vector is nonzero in positive dimension. -/
private lemma cayleySplitCoeffs_ne_zero (r : ℕ) [NeZero r] :
    cayleySplitCoeffs r ≠ 0 := by
  -- Coordinate `0` distinguishes the selector from the zero vector.
  intro hzero
  have hcoord := congrFun hzero (0 : Fin r)
  simp [cayleySplitCoeffs] at hcoord

/-- The all-ones selector is supported on the full coordinate set. -/
private lemma cayleySplitCoeffs_zero_on_compl (r : ℕ) :
    ∀ j ∈ (Finset.univ : Finset (Fin r))ᶜ, cayleySplitCoeffs r j = 0 := by
  -- The complement of the full coordinate set is empty.
  intro j hj
  simp at hj

/-- The genuine split selecting the two endpoint simplex slices. -/
private def cayleySelectorSplit (r : ℕ) [NeZero r] :
    Split (Finset.univ : Finset (Fin r)) :=
  ⟨cayleySplitCoeffs r, 0, cayleySplitCoeffs_ne_zero r,
    cayleySplitCoeffs_zero_on_compl r⟩

/-- The selector split value is the ordinary coordinate sum. -/
private lemma cayleySelectorSplit_dot (r : ℕ) [NeZero r] (x : Fin r → ℝ) :
    Int.realDotProduct (cayleySelectorSplit r).π x = ∑ i : Fin r, x i := by
  -- Every integral selector coefficient is `1`.
  simp [Int.realDotProduct_eq_sum, cayleySelectorSplit, cayleySplitCoeffs]

/-- The lower selector branch is the translated negative simplex. -/
private lemma cayleySplitPrecursor_lowerBranch {r : ℕ} [NeZero r] :
    split_branch_lower (cayleySplitPrecursor r) (cayleySelectorSplit r).π
        (cayleySelectorSplit r).π0 =
      shiftedHalfAffineEquiv (cayleyAnchor r) ''
        ((fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r)) := by
  ext y
  constructor
  · intro hy
    rw [mem_split_branch_lower_iff, cayleySelectorSplit_dot] at hy
    have hsumUpper : ∑ i : Fin r, y i ≤ 0 := by
      simpa [cayleySelectorSplit] using hy.2
    have hsum : ∑ i : Fin r, y i = 0 := le_antisymm hsumUpper hy.1.1
    let z : Fin r → ℝ := fun i ↦ 2 * (cayleyAnchor r i - y i)
    have hz_nonneg : ∀ i, 0 ≤ z i := by
      intro i
      have hi := (hy.1.2.2 i).2
      rw [hsum] at hi
      dsimp [z]
      linarith
    have hz_sum : ∑ i : Fin r, z i = 1 := by
      calc
        ∑ i : Fin r, z i = 2 * ∑ i : Fin r, (cayleyAnchor r i - y i) := by
          simp only [z]
          rw [Finset.mul_sum]
        _ = 2 * ((∑ i : Fin r, cayleyAnchor r i) - ∑ i : Fin r, y i) := by
          rw [Finset.sum_sub_distrib]
        _ = 1 := by rw [sum_cayleyAnchor, hsum]; norm_num
    have hz : z ∈ standardSimplex ℝ (Fin r) := ⟨hz_nonneg, hz_sum⟩
    -- The precursor inequalities reconstruct the negative simplex coordinatewise.
    refine ⟨-z, ⟨z, hz, rfl⟩, ?_⟩
    ext i
    rw [shiftedHalfAffineEquiv_apply]
    simp [z]
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_split_branch_lower_iff, cayleySelectorSplit_dot]
    have hsum : ∑ i : Fin r,
        shiftedHalfAffineEquiv (cayleyAnchor r) (-z) i = 0 := by
      simp_rw [shiftedHalfAffineEquiv_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply]
      simp_rw [smul_eq_mul]
      rw [Finset.sum_add_distrib, sum_cayleyAnchor, ← Finset.mul_sum,
        Finset.sum_neg_distrib, hz.2]
      norm_num
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hsum], ?_⟩
      refine ⟨by rw [hsum]; norm_num, ?_⟩
      intro i
      constructor
      · have hzi : z i ≤ 1 := standardSimplex.le_one (⟨z, hz⟩ : standardSimplex ℝ (Fin r)) i
        rw [hsum, shiftedHalfAffineEquiv_apply]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
        dsimp
        linarith
      · have hzi := hz.1 i
        rw [hsum, shiftedHalfAffineEquiv_apply]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
        dsimp
        linarith
    · simpa only [cayleySelectorSplit, Int.cast_zero] using hsum.le

/-- The upper selector branch is the translated positive simplex. -/
private lemma cayleySplitPrecursor_upperBranch {r : ℕ} [NeZero r] :
    split_branch_upper (cayleySplitPrecursor r) (cayleySelectorSplit r).π
        (cayleySelectorSplit r).π0 =
      shiftedHalfAffineEquiv (cayleyAnchor r) '' standardSimplex ℝ (Fin r) := by
  ext y
  constructor
  · intro hy
    rw [mem_split_branch_upper_iff, cayleySelectorSplit_dot] at hy
    have hsumLower : 1 ≤ ∑ i : Fin r, y i := by
      simpa [cayleySelectorSplit] using hy.2
    have hsum : ∑ i : Fin r, y i = 1 := le_antisymm hy.1.2.1 hsumLower
    let z : Fin r → ℝ := fun i ↦ 2 * (y i - cayleyAnchor r i)
    have hz_nonneg : ∀ i, 0 ≤ z i := by
      intro i
      have hi := (hy.1.2.2 i).1
      rw [hsum] at hi
      dsimp [z]
      linarith
    have hz_sum : ∑ i : Fin r, z i = 1 := by
      calc
        ∑ i : Fin r, z i = 2 * ∑ i : Fin r, (y i - cayleyAnchor r i) := by
          simp only [z]
          rw [Finset.mul_sum]
        _ = 2 * ((∑ i : Fin r, y i) - ∑ i : Fin r, cayleyAnchor r i) := by
          rw [Finset.sum_sub_distrib]
        _ = 1 := by rw [sum_cayleyAnchor, hsum]; norm_num
    have hz : z ∈ standardSimplex ℝ (Fin r) := ⟨hz_nonneg, hz_sum⟩
    -- The precursor inequalities reconstruct the positive simplex coordinatewise.
    refine ⟨z, hz, ?_⟩
    ext i
    rw [shiftedHalfAffineEquiv_apply]
    simp [z]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_split_branch_upper_iff, cayleySelectorSplit_dot]
    have hsum : ∑ i : Fin r,
        shiftedHalfAffineEquiv (cayleyAnchor r) z i = 1 := by
      simp_rw [shiftedHalfAffineEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, sum_cayleyAnchor, ← Finset.mul_sum, hz.2]
      norm_num
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hsum]; norm_num, ?_⟩
      refine ⟨by rw [hsum], ?_⟩
      intro i
      constructor
      · have hzi := hz.1 i
        rw [hsum, shiftedHalfAffineEquiv_apply]
        simp only [Pi.add_apply, Pi.smul_apply]
        dsimp
        linarith
      · have hzi : z i ≤ 1 := standardSimplex.le_one (⟨z, hz⟩ : standardSimplex ℝ (Fin r)) i
        rw [hsum, shiftedHalfAffineEquiv_apply]
        simp only [Pi.add_apply, Pi.smul_apply]
        dsimp
        linarith
    · simpa only [cayleySelectorSplit, Int.cast_zero, zero_add] using hsum.ge

/-- The split-disjunctive hull is a shifted affine octahedron. -/
private lemma cayleySplitPrecursor_hull {r : ℕ} [NeZero r] :
    convexHull ℝ
        (split_branch_lower (cayleySplitPrecursor r) (cayleySelectorSplit r).π
            (cayleySelectorSplit r).π0 ∪
          split_branch_upper (cayleySplitPrecursor r) (cayleySelectorSplit r).π
            (cayleySelectorSplit r).π0) =
      shiftedHalfAffineEquiv (cayleyAnchor r) '' octahedron r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  -- Rewrite both selector slices, merge their images, and commute affine image with convex hull.
  rw [cayleySplitPrecursor_lowerBranch, cayleySplitPrecursor_upperBranch,
    ← Set.image_union]
  calc
    convexHull ℝ
        (shiftedHalfAffineEquiv (cayleyAnchor r) ''
          (((fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r)) ∪
            standardSimplex ℝ (Fin r))) =
      shiftedHalfAffineEquiv (cayleyAnchor r) ''
        convexHull ℝ
          (((fun z : Fin r → ℝ ↦ -z) '' standardSimplex ℝ (Fin r)) ∪
            standardSimplex ℝ (Fin r)) :=
        (AffineMap.image_convexHull
          (shiftedHalfAffineEquiv (cayleyAnchor r)).toAffineMap _).symm
    _ = shiftedHalfAffineEquiv (cayleyAnchor r) '' octahedron r := by
          rw [CrossPolytope.convexHull_neg_stdSimplex_union_eq_octahedron hr]

/-- The Cayley precursor's split hull inherits the exponential
octahedron facet lower bound. -/
private lemma cayleySplitPrecursor_facetCount_lowerBound {r : ℕ} [NeZero r] :
    ((2 ^ r : ℕ) : ℕ∞) ≤
      {F : Set (Fin r → ℝ) |
        IsFacetOf
          (convexHull ℝ
            (split_branch_lower (cayleySplitPrecursor r) (cayleySelectorSplit r).π
                (cayleySelectorSplit r).π0 ∪
              split_branch_upper (cayleySplitPrecursor r) (cayleySelectorSplit r).π
                (cayleySelectorSplit r).π0)) F}.encard := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [cayleySplitPrecursor_hull]
  -- First use the signed octahedron facets, then inject them through the affine copy.
  exact (CrossPolytope.facetCount_lowerBound hr).trans
    (facetCount_le_affineImage (shiftedHalfAffineEquiv (cayleyAnchor r)) (octahedron r))

/-- The dimension is half the row count remaining after the two sum constraints,
rounded down and bounded below by one. -/
private def cayleyFamilyDim (m : ℕ) : ℕ :=
  max 1 ((m - 2) / 2)

/-- The dimension is positive at every row count. -/
private lemma cayleyFamilyDim_pos (m : ℕ) : 0 < cayleyFamilyDim m := by
  -- The outer maximum supplies a coordinate even for the small unused row counts.
  simp [cayleyFamilyDim]

/-- The positive family dimension supplies the selector's nonzero
coordinate. -/
private def cayleyFamilyDim_neZero (m : ℕ) : NeZero (cayleyFamilyDim m) :=
  ⟨Nat.ne_of_gt (cayleyFamilyDim_pos m)⟩

/-- The matrix is the Cayley matrix at row count `2r + 2` for the chosen dimension `r`,
and the zero matrix at other row counts. -/
private noncomputable def cayleyFamilyMatrix (m : ℕ) :
    Matrix (Fin m) (Fin (cayleyFamilyDim m)) ℝ :=
  if h : m = 2 * cayleyFamilyDim m + 2 then
    fun k ↦
      @cayleyConstraintMatrix (cayleyFamilyDim m) (cayleyFamilyDim_neZero m)
        (Fin.cast h k)
  else
    0

/-- The family right-hand side matches the selected matrix branch. -/
private noncomputable def cayleyFamilyRhs (m : ℕ) : Fin m → ℝ :=
  if h : m = 2 * cayleyFamilyDim m + 2 then
    fun k ↦ @cayleyConstraintRhs (cayleyFamilyDim m) (cayleyFamilyDim_neZero m) (Fin.cast h k)
  else
    0

/-- The precursor family is defined by its exact-row presentation. -/
private noncomputable def cayleyFamilyPolyhedron (m : ℕ) :
    Set (Fin (cayleyFamilyDim m) → ℝ) :=
  primal_feasible_region (cayleyFamilyMatrix m) (cayleyFamilyRhs m)

/-- The family always uses the genuine full-support selector split. -/
private def cayleyFamilySplit (m : ℕ) :
    Split (Finset.univ : Finset (Fin (cayleyFamilyDim m))) :=
  @cayleySelectorSplit (cayleyFamilyDim m) (cayleyFamilyDim_neZero m)

/-- The lower family member is the actual lower selector branch. -/
private noncomputable def cayleyFamilyLower (m : ℕ) :
    Set (Fin (cayleyFamilyDim m) → ℝ) :=
  split_branch_lower (cayleyFamilyPolyhedron m) (cayleyFamilySplit m).π
    (cayleyFamilySplit m).π0

/-- The upper family member is the actual upper selector branch. -/
private noncomputable def cayleyFamilyUpper (m : ℕ) :
    Set (Fin (cayleyFamilyDim m) → ℝ) :=
  split_branch_upper (cayleyFamilyPolyhedron m) (cayleyFamilySplit m).π
    (cayleyFamilySplit m).π0

/-- At row count `2r+2`, the family dimension is exactly `r`. -/
private lemma cayleyFamilyDim_two_mul_add_two {r : ℕ} (hr : 0 < r) :
    cayleyFamilyDim (2 * r + 2) = r := by
  -- Subtraction and division undo the chosen even row count, and positivity removes the maximum.
  simp [cayleyFamilyDim, Nat.max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt hr))]

/-- At a fitted row count the presented family member is the Cayley
precursor. -/
private lemma cayleyFamilyPolyhedron_two_mul_add_two {r : ℕ} (hr : 0 < r) :
    cayleyFamilyPolyhedron (2 * r + 2) =
      @cayleySplitPrecursor (cayleyFamilyDim (2 * r + 2))
        (cayleyFamilyDim_neZero (2 * r + 2)) := by
  have hd : cayleyFamilyDim (2 * r + 2) = r := cayleyFamilyDim_two_mul_add_two hr
  have hrows : 2 * r + 2 = 2 * cayleyFamilyDim (2 * r + 2) + 2 := by
    rw [hd]
  -- Select the fitted matrix branch and discard the proof-only row cast.
  let A := @cayleyConstraintMatrix (cayleyFamilyDim (2 * r + 2))
    (cayleyFamilyDim_neZero (2 * r + 2))
  let b := @cayleyConstraintRhs (cayleyFamilyDim (2 * r + 2))
    (cayleyFamilyDim_neZero (2 * r + 2))
  let A' : Matrix (Fin (2 * r + 2)) (Fin (cayleyFamilyDim (2 * r + 2))) ℝ :=
    Matrix.of (fun i j ↦ A (Fin.cast hrows i) j)
  let b' : Fin (2 * r + 2) → ℝ := fun i ↦ b (Fin.cast hrows i)
  have hmatrix : cayleyFamilyMatrix (2 * r + 2) = A' := by
    unfold cayleyFamilyMatrix
    exact dite_eq_left hrows
  have hrhs : cayleyFamilyRhs (2 * r + 2) = b' := by
    unfold cayleyFamilyRhs
    exact dite_eq_left hrows
  rw [cayleyFamilyPolyhedron, hmatrix, hrhs, cayleySplitPrecursor_eq_polyhedron]
  refine Set.ext fun x ↦ ?_
  change (A' *ᵥ x ≤ b') ↔ (A *ᵥ x ≤ b)
  constructor
  · intro hx k
    have hk : Fin.cast hrows (Fin.cast hrows.symm k) = k := Fin.ext rfl
    simpa only [A', b', Matrix.mulVec, Matrix.of_apply, hk] using hx (Fin.cast hrows.symm k)
  · intro hx k
    simpa only [A', b', Matrix.mulVec, Matrix.of_apply] using hx (Fin.cast hrows k)

/-- Every fitted family member retains the exponential facet lower
bound. -/
private lemma cayleyFamily_facetCount_lowerBound {r : ℕ} (hr : 0 < r) :
    ((2 ^ r : ℕ) : ℕ∞) ≤
      {F : Set (Fin (cayleyFamilyDim (2 * r + 2)) → ℝ) |
        IsFacetOf
          (convexHull ℝ
            (cayleyFamilyLower (2 * r + 2) ∪
              cayleyFamilyUpper (2 * r + 2))) F}.encard := by
  have hd : cayleyFamilyDim (2 * r + 2) = r := cayleyFamilyDim_two_mul_add_two hr
  -- Normalize the fitted family data to the already-counted precursor and selector.
  calc
    ((2 ^ r : ℕ) : ℕ∞) =
        ((2 ^ cayleyFamilyDim (2 * r + 2) : ℕ) : ℕ∞) := by rw [hd]
    _ ≤ {F : Set (Fin (cayleyFamilyDim (2 * r + 2)) → ℝ) |
          IsFacetOf
            (convexHull ℝ
              (cayleyFamilyLower (2 * r + 2) ∪
                cayleyFamilyUpper (2 * r + 2))) F}.encard := by
          rw [cayleyFamilyLower, cayleyFamilyUpper, cayleyFamilySplit,
            cayleyFamilyPolyhedron_two_mul_add_two hr]
          exact @cayleySplitPrecursor_facetCount_lowerBound _ (cayleyFamilyDim_neZero (2 * r + 2))

/-- From dimension four onward, the exponential bound dominates the
square bound used in the final growth estimate. -/
private lemma square_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
      rw [pow_succ]
      nlinarith

/-- There is a family with an `m`-row matrix presentation and a supported split for each
index `m`. For every natural coefficient `C`, some member has more than `C * m` facets in its
split hull. Both the dimension and the designated integer coordinates may vary with `m`. -/
theorem exists_superlinearFacetGrowth :
    ∃ d : ℕ → ℕ, ∃ P : ∀ m : ℕ, Set (Fin (d m) → ℝ),
      ∃ I : ∀ m : ℕ, Finset (Fin (d m)),
        ∃ Pi1 Pi2 : ∀ m : ℕ, Set (Fin (d m) → ℝ),
        ∃ _hP : HasRowCountPresentations d P,
          ∃ _hsplit : IsSplitFamily d I P Pi1 Pi2,
            HasSuperlinearFacetGrowth d Pi1 Pi2 := by
  classical
  -- The fitted row counts give affine octahedra. Other row counts use a zero matrix and bound.
  refine ⟨cayleyFamilyDim, cayleyFamilyPolyhedron,
    fun m ↦ (Finset.univ : Finset (Fin (cayleyFamilyDim m))),
    cayleyFamilyLower, cayleyFamilyUpper, ?_, ?_, ?_⟩
  · intro m
    -- The family was defined directly from an `m`-row matrix and right-hand side.
    exact ⟨cayleyFamilyMatrix m, cayleyFamilyRhs m, rfl⟩
  · intro m
    -- Both displayed branches are, by definition, cut out by the same genuine selector split.
    exact ⟨cayleyFamilySplit m, rfl, rfl⟩
  · intro C
    let r : ℕ := 4 * (C + 1)
    let m : ℕ := 2 * r + 2
    refine ⟨m, ?_⟩
    have hr : 0 < r := by
      dsimp [r]
      omega
    have hr4 : 4 ≤ r := by
      dsimp [r]
      omega
    have hlinear_square : C * m < r * r := by
      dsimp [m, r]
      nlinarith
    have hlinear_pow : C * m < 2 ^ r :=
      hlinear_square.trans_le (square_le_two_pow hr4)
    have hcoe : ((C * m : ℕ) : ℕ∞) < ((2 ^ r : ℕ) : ℕ∞) := by
      exact_mod_cast hlinear_pow
    -- The fitted family member has at least `2^r` facets, which beats the chosen linear value.
    exact hcoe.trans_le (by
      simpa [m] using cayleyFamily_facetCount_lowerBound hr)

end SplitFacetGrowth
