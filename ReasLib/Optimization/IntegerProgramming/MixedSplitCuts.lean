/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixedSplitClosure
public import ReasLib.Optimization.IntegerProgramming.MixedGomoryCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Gomory cuts and the mixed split closure

A mixed Gomory fractional cut is valid on the split hull for the integral
normal obtained from its row multiplier and the threshold given by the floor
of the multiplied right-hand side. To compare the mixed and flattened
formulations, the split normal is extended by zeros on the continuous
coordinates. When the integer block is nonempty, the split closure is exactly
the relaxation obtained by imposing all mixed Gomory fractional cuts whose
multipliers have linearly independent support rows.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.1.
-/

open scoped Matrix

variable {nI nC : ℕ}

/-- Appending a zero
continuous block preserves nonzeroness of an integer split vector. -/
private lemma flatMixedSplitNonzero
    {π : Fin nI → ℤ}
    (hπ : π ≠ 0) :
    Fin.append π (fun _ : Fin nC ↦ (0 : ℤ)) ≠ 0 := by
  -- Restriction to the integer block recovers the original split vector.
  intro happ
  apply hπ
  funext j
  have hcoord := congrFun happ (Fin.castAdd nC j)
  simpa using hcoord

/-- A split using all
flattened coordinates has a vacuous continuous-coordinate condition. -/
private lemma flatMixedSplitZeroOnContinuous
    (π : Fin nI → ℤ) :
    ∀ j ∈ (Finset.univ : Finset (Fin (nI + nC)))ᶜ,
      Fin.append π (fun _ : Fin nC ↦ (0 : ℤ)) j = 0 := by
  -- The complement of `Finset.univ` is empty.
  intro j hj
  simp at hj

/-- The split on the flattened space extends the integer normal by zeros on the continuous block. -/
private def flatMixedSplit
    (π : Fin nI → ℤ)
    (π0 : ℤ)
    (hπ : π ≠ 0) :
    Split (Finset.univ : Finset (Fin (nI + nC))) where
  π := Fin.append π (fun _ : Fin nC ↦ (0 : ℤ))
  π0 := π0
  nonzero := flatMixedSplitNonzero (nC := nC) hπ
  zero_on_continuous := flatMixedSplitZeroOnContinuous (nC := nC) π

/-- On the integer block, the flattened split retains the original split coefficients. -/
private lemma flatMixedSplitApplyCastAdd
    (π : Fin nI → ℤ) (π0 : ℤ) (hπ : π ≠ 0) (j : Fin nI) :
    (flatMixedSplit (nC := nC) π π0 hπ).π (Fin.castAdd nC j) = π j := by
  simp [flatMixedSplit]

/-- On the continuous block, all coefficients of the flattened split vanish. -/
private lemma flatMixedSplitApplyNatAdd
    (π : Fin nI → ℤ) (π0 : ℤ) (hπ : π ≠ 0) (j : Fin nC) :
    (flatMixedSplit π π0 hπ).π (Fin.natAdd nI j) = 0 := by
  simp [flatMixedSplit]

/-- Flattening a mixed
split hull of a matrix polyhedron gives the corresponding split polyhedron. -/
private lemma memMixedSplitHullIffFlatSplitPolyhedron
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (π0 : ℤ)
    (hπ : π ≠ 0)
    (xy : MixedRealPoint nI nC) :
    xy ∈ mixed_split_hull (real_mixed_polyhedron A_I A_C b) π π0 ↔
      Fin.append xy.1 xy.2 ∈
        split_polyhedron (mixedConstraintMatrix A_I A_C) b
          (flatMixedSplit π π0 hπ) := by
  have hflatSet :
      Fin.appendEquiv nI nC '' mixed_split_hull (real_mixed_polyhedron A_I A_C b) π π0 =
        split_polyhedron (mixedConstraintMatrix A_I A_C) b
          (flatMixedSplit π π0 hπ) := by
    -- Apply the two established flattening interfaces once at the set level.
    rw [appendEquiv_image_mixed_split_hull,
      image_real_mixed_polyhedron_eq_polyhedron_le_set A_I A_C b]
    rfl
  constructor
  · intro hxy
    have hflatImage :
        Fin.appendEquiv nI nC xy ∈
          Fin.appendEquiv nI nC '' mixed_split_hull
            (real_mixed_polyhedron A_I A_C b) π π0 :=
      ⟨xy, hxy, rfl⟩
    rw [hflatSet] at hflatImage
    simpa [Fin.appendEquiv] using hflatImage
  · intro hflat
    have hflatImage :
        Fin.appendEquiv nI nC xy ∈
          Fin.appendEquiv nI nC '' mixed_split_hull
            (real_mixed_polyhedron A_I A_C b) π π0 := by
      rw [hflatSet]
      simpa [Fin.appendEquiv] using hflat
    rcases hflatImage with ⟨xyPreimage, hxyPreimageMem, hxyPreimageEq⟩
    have hxyEq : xyPreimage = xy :=
      (Fin.appendEquiv nI nC).injective hxyPreimageEq
    simpa [hxyEq] using hxyPreimageMem

/-- A basic multiplier
for the flattened split is exactly an independent-support mixed row multiplier. -/
private lemma memBasicRowMultiplierSetFlatMixedSplitIff
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (π : Fin nI → ℤ)
    (π0 : ℤ)
    (hπ : π ≠ 0)
    (u : Fin m → ℝ) :
    u ∈ basic_row_multiplier_set (mixedConstraintMatrix A_I A_C)
        (flatMixedSplit π π0 hπ).π ↔
      u ᵥ* A_I = (fun j : Fin nI ↦ (π j : ℝ)) ∧
        u ᵥ* A_C = 0 ∧
          RowMultiplierHasIndependentSupportRows (mixedConstraintMatrix A_I A_C) u := by
  constructor
  · intro hu
    rcases (mem_basic_row_multiplier_set_iff
        (mixedConstraintMatrix A_I A_C) (flatMixedSplit π π0 hπ).π u).mp hu with
      ⟨huRow, huIndep⟩
    refine ⟨?_, ?_, huIndep⟩
    · -- Read the integer block of the flattened row equation.
      ext j
      have hcoord := congrFun huRow (Fin.castAdd nC j)
      simpa only [vecMul_mixedConstraintMatrix_castAdd, flatMixedSplitApplyCastAdd]
        using hcoord
    · -- Read the continuous block of the same row equation.
      ext j
      have hcoord := congrFun huRow (Fin.natAdd nI j)
      simpa only [vecMul_mixedConstraintMatrix_natAdd, flatMixedSplitApplyNatAdd,
        Int.cast_zero, Pi.zero_apply] using hcoord
  · rintro ⟨huAI, huAC, huIndep⟩
    refine (mem_basic_row_multiplier_set_iff
      (mixedConstraintMatrix A_I A_C) (flatMixedSplit π π0 hπ).π u).2 ?_
    refine ⟨?_, huIndep⟩
    -- Reassemble the two block equations into the flattened row equation.
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro jI
      simpa only [vecMul_mixedConstraintMatrix_castAdd, flatMixedSplitApplyCastAdd]
        using congrFun huAI jI
    · intro jC
      simpa only [vecMul_mixedConstraintMatrix_natAdd, flatMixedSplitApplyNatAdd,
        Int.cast_zero, Pi.zero_apply] using congrFun huAC jC

/-- At threshold `π0 = ⌊u ⬝ᵥ b⌋`, evaluating the flat split cut on the appended point gives
the mixed Gomory fractional-cut value. -/
private lemma splitCutValueFlatMixedEqMixedGomoryOfFloorEq
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (xy : MixedRealPoint nI nC)
    (π0 : ℤ)
    (hfloor : Int.floor (u ⬝ᵥ b) = π0) :
    split_cut_value (mixedConstraintMatrix A_I A_C) b u π0 (Fin.append xy.1 xy.2) =
      mixed_gomory_fractional_cut_value A_I A_C b u xy := by
  rw [mixed_gomory_fractional_cut_value_eq_split_cut_value, hfloor]

/-- A violating basic
flat multiplier supplies the corresponding mixed multiplier and identifies its floor. -/
private lemma flatBasicViolationToMixedMultiplier
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (π0 : ℤ)
    (hπ : π ≠ 0)
    (u : Fin m → ℝ)
    (huBasic :
      u ∈ basic_row_multiplier_set (mixedConstraintMatrix A_I A_C)
        (flatMixedSplit π π0 hπ).π)
    (hub_left : (π0 : ℝ) < u ⬝ᵥ b)
    (hub_right : u ⬝ᵥ b < (π0 : ℝ) + 1) :
    IsMixedGomoryFractionalCutMultiplier A_I A_C b u ∧
      RowMultiplierHasIndependentSupportRows (mixedConstraintMatrix A_I A_C) u ∧
      Int.floor (u ⬝ᵥ b) = π0 := by
  rcases (memBasicRowMultiplierSetFlatMixedSplitIff
      A_I A_C π π0 hπ u).mp huBasic with ⟨huAI, huAC, huIndep⟩
  have huMixed : IsMixedGomoryFractionalCutMultiplier A_I A_C b u := by
    -- The strict strip inequalities rule out an integral right-hand-side value.
    refine ⟨?_, huAC, ?_⟩
    · intro j
      refine ⟨π j, ?_⟩
      simpa using congrFun huAI j
    · rintro ⟨z, hz⟩
      rw [hz] at hub_left hub_right
      have hz_lower : π0 < z := by
        exact_mod_cast hub_left
      have hz_upper : π0 + 1 ≤ z := Int.add_one_le_iff.mpr hz_lower
      have hz_upper_real : (π0 : ℝ) + 1 ≤ (z : ℝ) := by
        exact_mod_cast hz_upper
      linarith
  have hfloor : Int.floor (u ⬝ᵥ b) = π0 := by
    -- The strip is precisely the interval selecting this floor value.
    have hbounds :
        (π0 : ℝ) ≤ u ⬝ᵥ b ∧ u ⬝ᵥ b < (π0 : ℝ) + 1 := by
      exact ⟨le_of_lt hub_left, hub_right⟩
    exact Int.floor_eq_iff.mpr hbounds
  exact ⟨huMixed, huIndep, hfloor⟩

/-- An ambient feasible
point belongs to every mixed hull cut out by the zero split vector. -/
private lemma memMixedSplitHullZeroOfMemRealMixedPolyhedron
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    {xy : MixedRealPoint nI nC}
    (hxy : xy ∈ real_mixed_polyhedron A_I A_C b)
    (π0 : ℤ) :
    xy ∈ mixed_split_hull (real_mixed_polyhedron A_I A_C b)
      (fun _ : Fin nI ↦ 0) π0 := by
  rw [mixed_split_hull]
  by_cases hπ0 : 0 ≤ π0
  · -- For nonnegative `π₀`, the lower branch contains every feasible point.
    refine subset_convexHull ℝ _ (Or.inl ?_)
    refine ⟨hxy, ?_⟩
    simp [hπ0]
  · -- Otherwise the upper branch contains every feasible point.
    have hupperInt : π0 + 1 ≤ 0 := Int.add_one_le_iff.mpr (lt_of_not_ge hπ0)
    refine subset_convexHull ℝ _ (Or.inr ?_)
    refine ⟨hxy, ?_⟩
    have hupperReal : (π0 : ℝ) + 1 ≤ (0 : ℝ) := by
      exact_mod_cast hupperInt
    simpa using hupperReal

/-- The difference of
positive- and negative-part slack evaluations is the scalar split gap. -/
private lemma mixedRowSlackGapEq
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (hπ : u ᵥ* A_I = fun i : Fin nI ↦ (π i : ℝ))
    (hAC : u ᵥ* A_C = 0)
    (xy : MixedRealPoint nI nC) :
    row_multiplier_pos u ⬝ᵥ (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) -
        row_multiplier_neg u ⬝ᵥ (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) =
      u ⬝ᵥ b - Int.realDotProduct π xy.1 := by
  have hdecomp : row_multiplier_pos u - row_multiplier_neg u = u := by
    -- The positive and negative parts reconstruct each coordinate of `u`.
    ext i
    by_cases hi : 0 ≤ u i
    · have hneg : -u i ≤ 0 := by
        linarith
      simp [row_multiplier_pos, row_multiplier_neg, hi, hneg]
    · have hiNeg : u i < 0 := lt_of_not_ge hi
      have hneg : 0 ≤ -u i := by
        linarith
      simp [row_multiplier_pos, row_multiplier_neg, hiNeg.le, hneg]
  have hAu : u ⬝ᵥ (A_I *ᵥ xy.1) = Int.realDotProduct π xy.1 := by
    rw [Matrix.dotProduct_mulVec, hπ, Int.realDotProduct]
  have hCu : u ⬝ᵥ (A_C *ᵥ xy.2) = 0 := by
    simp [Matrix.dotProduct_mulVec, hAC]
  calc
    row_multiplier_pos u ⬝ᵥ (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) -
        row_multiplier_neg u ⬝ᵥ (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) =
        (row_multiplier_pos u - row_multiplier_neg u) ⬝ᵥ
          (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) := by
            rw [sub_dotProduct]
    _ = u ⬝ᵥ (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) := by
          rw [hdecomp]
    _ = u ⬝ᵥ b - u ⬝ᵥ (A_I *ᵥ xy.1 + A_C *ᵥ xy.2) := by
          rw [dotProduct_sub]
    _ = u ⬝ᵥ b - (u ⬝ᵥ (A_I *ᵥ xy.1) + u ⬝ᵥ (A_C *ᵥ xy.2)) := by
          rw [dotProduct_add]
    _ = u ⬝ᵥ b - Int.realDotProduct π xy.1 := by
          rw [hAu, hCu]
          ring

/-- A mixed Gomory cut
is valid on the lower branch of its associated split. -/
private lemma mixedGomoryCutValidOnLowerBranch
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (hπ : u ᵥ* A_I = fun i : Fin nI ↦ (π i : ℝ))
    (hAC : u ᵥ* A_C = 0)
    (hub_nonint : ¬ ∃ z : ℤ, u ⬝ᵥ b = (z : ℝ))
    (xy : MixedRealPoint nI nC)
    (hslack : A_I *ᵥ xy.1 + A_C *ᵥ xy.2 ≤ b)
    (hlower : Int.realDotProduct π xy.1 ≤ Int.floor (u ⬝ᵥ b)) :
    1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy := by
  let r : Fin m → ℝ := b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)
  let s1 : ℝ := row_multiplier_pos u ⬝ᵥ r
  let s2 : ℝ := row_multiplier_neg u ⬝ᵥ r
  have hub_not_mem : u ⬝ᵥ b ∉ Set.range (Int.cast : ℤ → ℝ) := by
    simpa [Set.mem_range, eq_comm] using hub_nonint
  have hf_ne : Int.fract (u ⬝ᵥ b) ≠ 0 :=
    (Int.fract_ne_zero_iff).2 hub_not_mem
  have hf_pos : 0 < Int.fract (u ⬝ᵥ b) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hf_ne.symm
  have hf_lt_one : Int.fract (u ⬝ᵥ b) < 1 := Int.fract_lt_one _
  have hr_nonneg : 0 ≤ r := by
    -- Feasibility makes every slack coordinate nonnegative.
    intro i
    exact sub_nonneg.mpr (hslack i)
  have hneg_nonneg : 0 ≤ row_multiplier_neg u := by
    intro i
    simp [row_multiplier_neg]
  have hs2_nonneg : 0 ≤ s2 :=
    dotProduct_nonneg_of_nonneg hneg_nonneg hr_nonneg
  have hgapEq : s1 - s2 = u ⬝ᵥ b - Int.realDotProduct π xy.1 := by
    simpa [r, s1, s2] using mixedRowSlackGapEq A_I A_C b u π hπ hAC xy
  have hgap : Int.fract (u ⬝ᵥ b) ≤ s1 - s2 := by
    rw [hgapEq, ← Int.self_sub_floor (u ⬝ᵥ b)]
    linarith
  -- The scalar fractional-cut estimate closes the normalized inequality.
  simpa [mixed_gomory_fractional_cut_value_eq, r, s1, s2] using
    one_le_fractionalCutExpr_of_lowerGap hf_pos hf_lt_one hs2_nonneg hgap

/-- A mixed Gomory cut
is valid on the upper branch of its associated split. -/
private lemma mixedGomoryCutValidOnUpperBranch
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (hπ : u ᵥ* A_I = fun i : Fin nI ↦ (π i : ℝ))
    (hAC : u ᵥ* A_C = 0)
    (hub_nonint : ¬ ∃ z : ℤ, u ⬝ᵥ b = (z : ℝ))
    (xy : MixedRealPoint nI nC)
    (hslack : A_I *ᵥ xy.1 + A_C *ᵥ xy.2 ≤ b)
    (hupper : (Int.floor (u ⬝ᵥ b) : ℝ) + 1 ≤ Int.realDotProduct π xy.1) :
    1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy := by
  let r : Fin m → ℝ := b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)
  let s1 : ℝ := row_multiplier_pos u ⬝ᵥ r
  let s2 : ℝ := row_multiplier_neg u ⬝ᵥ r
  have hub_not_mem : u ⬝ᵥ b ∉ Set.range (Int.cast : ℤ → ℝ) := by
    simpa [Set.mem_range, eq_comm] using hub_nonint
  have hf_ne : Int.fract (u ⬝ᵥ b) ≠ 0 :=
    (Int.fract_ne_zero_iff).2 hub_not_mem
  have hf_pos : 0 < Int.fract (u ⬝ᵥ b) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hf_ne.symm
  have hf_lt_one : Int.fract (u ⬝ᵥ b) < 1 := Int.fract_lt_one _
  have hr_nonneg : 0 ≤ r := by
    -- Feasibility makes every slack coordinate nonnegative.
    intro i
    exact sub_nonneg.mpr (hslack i)
  have hpos_nonneg : 0 ≤ row_multiplier_pos u := by
    intro i
    simp [row_multiplier_pos]
  have hs1_nonneg : 0 ≤ s1 :=
    dotProduct_nonneg_of_nonneg hpos_nonneg hr_nonneg
  have hgapEq : s1 - s2 = u ⬝ᵥ b - Int.realDotProduct π xy.1 := by
    simpa [r, s1, s2] using mixedRowSlackGapEq A_I A_C b u π hπ hAC xy
  have hgap : 1 - Int.fract (u ⬝ᵥ b) ≤ s2 - s1 := by
    have hfract :
        1 - Int.fract (u ⬝ᵥ b) = (Int.floor (u ⬝ᵥ b) : ℝ) + 1 - u ⬝ᵥ b := by
      calc
        1 - Int.fract (u ⬝ᵥ b) =
            1 - (u ⬝ᵥ b - (Int.floor (u ⬝ᵥ b) : ℝ)) := by
              rw [Int.self_sub_floor]
        _ = (Int.floor (u ⬝ᵥ b) : ℝ) + 1 - u ⬝ᵥ b := by
              ring
    have hreverseGap : s2 - s1 = Int.realDotProduct π xy.1 - u ⬝ᵥ b := by
      linarith [hgapEq]
    rw [hfract, hreverseGap]
    linarith
  -- The symmetric scalar estimate closes the normalized inequality.
  simpa [mixed_gomory_fractional_cut_value_eq, r, s1, s2] using
    one_le_fractionalCutExpr_of_upperGap hf_pos hf_lt_one hs1_nonneg hgap

/-- A mixed Gomory cut
value is affine on binary convex combinations. -/
private lemma mixedGomoryCutValueConvexCombination
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (α β : ℝ)
    (hαβ : α + β = 1)
    (x y : MixedRealPoint nI nC) :
    mixed_gomory_fractional_cut_value A_I A_C b u (α • x + β • y) =
      α * mixed_gomory_fractional_cut_value A_I A_C b u x +
        β * mixed_gomory_fractional_cut_value A_I A_C b u y := by
  have hslack :
      b - (A_I *ᵥ (α • x.1 + β • y.1) + A_C *ᵥ (α • x.2 + β • y.2)) =
        α • (b - (A_I *ᵥ x.1 + A_C *ᵥ x.2)) +
          β • (b - (A_I *ᵥ y.1 + A_C *ᵥ y.2)) := by
    -- Matrix multiplication distributes over the convex combination.
    ext i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hβ : β = 1 - α := by
      linarith
    rw [hβ]
    ring
  have hcutCombo :
      mixed_gomory_fractional_cut_value A_I A_C b u (α • x + β • y) =
        row_multiplier_pos u ⬝ᵥ
            (b - (A_I *ᵥ (α • x.1 + β • y.1) + A_C *ᵥ (α • x.2 + β • y.2))) /
          Int.fract (u ⬝ᵥ b) +
          row_multiplier_neg u ⬝ᵥ
            (b - (A_I *ᵥ (α • x.1 + β • y.1) + A_C *ᵥ (α • x.2 + β • y.2))) /
            (1 - Int.fract (u ⬝ᵥ b)) := by
    simpa using mixed_gomory_fractional_cut_value_eq A_I A_C b u (α • x + β • y)
  rw [hcutCombo, mixed_gomory_fractional_cut_value_eq,
    mixed_gomory_fractional_cut_value_eq]
  rw [hslack, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp [smul_eq_mul]
  ring

/-- The halfspace of
points satisfying one mixed Gomory cut is convex. -/
private lemma mixedGomoryCutHalfspaceConvex
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ) :
    Convex ℝ
      {xy : MixedRealPoint nI nC |
        1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy} := by
  intro x hx y hy α β hα_nonneg hβ_nonneg hαβ
  -- Affinity turns the two endpoint inequalities into the convex-combination inequality.
  have hxBound : 1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u x := hx
  have hyBound : 1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u y := hy
  change 1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u (α • x + β • y)
  rw [mixedGomoryCutValueConvexCombination A_I A_C b u α β hαβ x y]
  nlinarith [hxBound, hyBound]

/-- If `u A_I` is the real cast of the integral row `π`, `u A_C = 0`, and `u b` is nonintegral,
the mixed Gomory fractional cut is valid throughout the split hull of the mixed polyhedron
with normal `π` and threshold `⌊u b⌋`. -/
public theorem mixedGomoryCutValidOnSplitHull
    {m nI nC : ℕ}
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (hπ : u ᵥ* A_I = fun i : Fin nI ↦ (π i : ℝ))
    (hAC : u ᵥ* A_C = 0)
    (hub_nonint : ¬ ∃ z : ℤ, u ⬝ᵥ b = (z : ℝ))
    (xy : MixedRealPoint nI nC)
    (hxy :
      xy ∈ mixed_split_hull (real_mixed_polyhedron A_I A_C b) π
        (Int.floor (u ⬝ᵥ b))) :
    1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy := by
  rw [mixed_split_hull] at hxy
  have hsubset :
      {z : MixedRealPoint nI nC |
          z ∈ real_mixed_polyhedron A_I A_C b ∧
            (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ z.1 ≤ (Int.floor (u ⬝ᵥ b) : ℝ)} ∪
        {z : MixedRealPoint nI nC |
          z ∈ real_mixed_polyhedron A_I A_C b ∧
            (Int.floor (u ⬝ᵥ b) : ℝ) + 1 ≤
              (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ z.1} ⊆
        {z : MixedRealPoint nI nC |
          1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u z} := by
    intro z hz
    rcases hz with hz | hz
    · -- Apply the lower-branch scalar estimate after exposing matrix feasibility.
      exact mixedGomoryCutValidOnLowerBranch A_I A_C b u π hπ hAC hub_nonint z
        (mem_real_mixed_polyhedron_iff.mp hz.1) hz.2
    · -- Apply the symmetric upper-branch estimate.
      exact mixedGomoryCutValidOnUpperBranch A_I A_C b u π hπ hAC hub_nonint z
        (mem_real_mixed_polyhedron_iff.mp hz.1) hz.2
  exact convexHull_min hsubset (mixedGomoryCutHalfspaceConvex A_I A_C b u) hxy

/-- A mixed Gomory fractional-cut multiplier `u` gives a valid cut throughout the split hull
of the mixed polyhedron with integral normal `π` representing `u A_I` and threshold `⌊u b⌋`. -/
public theorem mixedGomoryCutValidOnSplitHullOfMultiplier
    {m nI nC : ℕ}
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (hπ : u ᵥ* A_I = fun i : Fin nI ↦ (π i : ℝ))
    (hu : IsMixedGomoryFractionalCutMultiplier A_I A_C b u)
    (xy : MixedRealPoint nI nC)
    (hxy :
      xy ∈ mixed_split_hull (real_mixed_polyhedron A_I A_C b) π
        (Int.floor (u ⬝ᵥ b))) :
    1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy :=
  mixedGomoryCutValidOnSplitHull A_I A_C b u π hπ hu.2.1 hu.2.2 xy hxy

/-- The points of the mixed polyhedron satisfying every mixed Gomory fractional cut generated
by a row multiplier `u` with integral `u A_I`, vanishing `u A_C`, nonintegral `u b`,
and linearly independent support rows in the concatenated matrix. -/
@[expose] public def IntegerBlock.independentSupportCuts
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ) : Set (MixedRealPoint nI nC) :=
  {xy | xy ∈ real_mixed_polyhedron A_I A_C b ∧
    ∀ u : Fin m → ℝ,
      IsMixedGomoryFractionalCutMultiplier A_I A_C b u →
        RowMultiplierHasIndependentSupportRows (mixedConstraintMatrix A_I A_C) u →
          1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy}

/-- Membership in the independent-support cut set requires mixed feasibility and a cut value
of at least one for every mixed Gomory fractional-cut multiplier with independent support rows. -/
public theorem IntegerBlock.mem_independentSupportCuts_iff
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (xy : MixedRealPoint nI nC) :
    xy ∈ IntegerBlock.independentSupportCuts A_I A_C b ↔
      xy ∈ real_mixed_polyhedron A_I A_C b ∧
        ∀ u : Fin m → ℝ,
          IsMixedGomoryFractionalCutMultiplier A_I A_C b u →
            RowMultiplierHasIndependentSupportRows (mixedConstraintMatrix A_I A_C) u →
              1 ≤ mixed_gomory_fractional_cut_value A_I A_C b u xy :=
  Iff.rfl

/-- When the integer block is nonempty, membership in the mixed split closure implies mixed
feasibility and satisfaction of all independent-support mixed Gomory fractional cuts. -/
private lemma memIndependentSupportCutsOfMemSplitClosure
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (hnI : nI ≠ 0)
    {xy : MixedRealPoint nI nC}
    (hxyClosure : xy ∈ IntegerBlock.splitClosure (real_mixed_polyhedron A_I A_C b)) :
    xy ∈ IntegerBlock.independentSupportCuts A_I A_C b := by
  apply (IntegerBlock.mem_independentSupportCuts_iff A_I A_C b xy).2
  have hclosure := (IntegerBlock.mem_splitClosure_iff
    (real_mixed_polyhedron A_I A_C b) xy).mp hxyClosure
  have hnI_pos : 0 < nI := Nat.pos_of_ne_zero hnI
  let j0 : Fin nI := ⟨0, hnI_pos⟩
  let πstar : Fin nI → ℤ := Pi.single j0 1
  have hπstar : πstar ≠ 0 := by
    -- A distinguished integer coordinate witnesses nonzeroness.
    intro hzero
    have hcoord := congrFun hzero j0
    simp [πstar] at hcoord
  have hxyStar := hclosure ⟨πstar, hπstar⟩ 0
  have hxyFlat :
      Fin.append xy.1 xy.2 ∈
        split_polyhedron (mixedConstraintMatrix A_I A_C) b
          (flatMixedSplit πstar 0 hπstar) :=
    (memMixedSplitHullIffFlatSplitPolyhedron
      A_I A_C b πstar 0 hπstar xy).1 hxyStar
  have hxyPolyFlat := mem_polyhedron_of_memSplitPolyhedron
    (mixedConstraintMatrix A_I A_C) b
      (flatMixedSplit πstar 0 hπstar) hxyFlat
  have hxyPoly : xy ∈ real_mixed_polyhedron A_I A_C b := by
    -- Translate the flattened feasibility condition back to the mixed system.
    rw [mem_primal_feasible_region_iff _ _ _, mixedConstraintMatrix_mulVec_append] at hxyPolyFlat
    exact mem_real_mixed_polyhedron_iff.mpr hxyPolyFlat
  refine ⟨hxyPoly, ?_⟩
  intro u hu _huIndep
  classical
  choose πu hπu using hu.1
  have hπuEq : u ᵥ* A_I = fun j : Fin nI ↦ (πu j : ℝ) := by
    funext j
    exact hπu j
  by_cases hπu_zero : πu = 0
  · have hxyZero :
        xy ∈ mixed_split_hull (real_mixed_polyhedron A_I A_C b) πu
          (Int.floor (u ⬝ᵥ b)) := by
      rw [hπu_zero]
      exact memMixedSplitHullZeroOfMemRealMixedPolyhedron
          A_I A_C b hxyPoly (Int.floor (u ⬝ᵥ b))
    exact mixedGomoryCutValidOnSplitHullOfMultiplier
      A_I A_C b u πu hπuEq hu xy hxyZero
  · have hxySplit := hclosure ⟨πu, hπu_zero⟩ (Int.floor (u ⬝ᵥ b))
    exact mixedGomoryCutValidOnSplitHullOfMultiplier
      A_I A_C b u πu hπuEq hu xy hxySplit

/-- A feasible point satisfying all mixed Gomory fractional cuts from independent-support row
multipliers belongs to the mixed split closure, including when the integer block is empty. -/
public theorem IntegerBlock.mem_splitClosure_of_mem_independentSupportCuts
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    {xy : MixedRealPoint nI nC}
    (hxy : xy ∈ IntegerBlock.independentSupportCuts A_I A_C b) :
    xy ∈ IntegerBlock.splitClosure (real_mixed_polyhedron A_I A_C b) := by
  rcases (IntegerBlock.mem_independentSupportCuts_iff A_I A_C b xy).1 hxy with
    ⟨hxyPoly, hxyCuts⟩
  rw [IntegerBlock.mem_splitClosure_iff]
  intro π π0
  have hxyPolyFlat :
      Fin.append xy.1 xy.2 ∈ primal_feasible_region (mixedConstraintMatrix A_I A_C) b := by
    rw [mem_primal_feasible_region_iff _ _ _, mixedConstraintMatrix_mulVec_append]
    exact mem_real_mixed_polyhedron_iff.mp hxyPoly
  have hflat :
      Fin.append xy.1 xy.2 ∈
        split_polyhedron (mixedConstraintMatrix A_I A_C) b
          (flatMixedSplit π.1 π0 π.2) := by
    -- The fixed split hull is determined by its basic split cuts.
    rw [split_polyhedron_eq_basic_split_cut_system
      (mixedConstraintMatrix A_I A_C) b (flatMixedSplit π.1 π0 π.2)]
    refine (mem_basic_split_cut_system_iff
      (mixedConstraintMatrix A_I A_C) b
        (flatMixedSplit π.1 π0 π.2).π π0
          (Fin.append xy.1 xy.2)).2 ?_
    refine ⟨hxyPolyFlat, ?_⟩
    intro u huBasic hub_left hub_right
    rcases flatBasicViolationToMixedMultiplier
        A_I A_C b π.1 π0 π.2 u huBasic hub_left hub_right with
      ⟨huMixed, huIndep, hfloor⟩
    have hcut := hxyCuts u huMixed huIndep
    rw [splitCutValueFlatMixedEqMixedGomoryOfFloorEq A_I A_C b u xy π0 hfloor]
    exact hcut
  exact (memMixedSplitHullIffFlatSplitPolyhedron
    A_I A_C b π.1 π0 π.2 xy).2 hflat

/-- With a nonempty integer block, the mixed split closure of a real matrix polyhedron consists
of the feasible points satisfying every mixed Gomory fractional cut whose row multiplier has
linearly independent support rows. -/
public theorem IntegerBlock.splitClosure_eq_independentSupportCuts
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (hnI : nI ≠ 0) :
    IntegerBlock.splitClosure (real_mixed_polyhedron A_I A_C b) =
      IntegerBlock.independentSupportCuts A_I A_C b := by
  ext xy
  exact ⟨memIndependentSupportCutsOfMemSplitClosure A_I A_C b hnI,
    IntegerBlock.mem_splitClosure_of_mem_independentSupportCuts A_I A_C b⟩
