module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

public import ReasLib.Topology.Covering.PathConnected
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The branching interval

The branching interval is the subspace of `[0, 1] × ℕ` that retains every
branch over positive points and only branch zero over zero. Its projection
onto `[0, 1]` is a surjective local homeomorphism, with local charts taken
inside a single branch.

The fiber over zero is a singleton, while every neighborhood of zero
contains positive points with distinct lifts. Thus the projection fails
the local product condition for a path-connected covering.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 3.9.
-/

@[expose] public section

open Filter Set Topology

/-- The branching interval obtained from countably many copies of `(0,1]` and a single point over
`0`. -/
abbrev BranchingInterval : Type :=
  { z : unitInterval × ℕ // ((z.1 : ℝ) = 0 → z.2 = 0) }

namespace BranchingInterval

/-- The projection to the closed unit interval forgets the branch index. It is a surjective local
homeomorphism that fails to be a path-connected covering map. -/
def proj : BranchingInterval → unitInterval :=
  fun z ↦ z.1.1

/-- The section on branch `0` inserts a point of the closed unit interval with index `0`. -/
def zeroBranchPoint (x : unitInterval) : BranchingInterval :=
  ⟨⟨x, 0⟩, fun _ ↦ rfl⟩

/-- Projecting the lift on branch 0 recovers the original base point. -/
@[simp] theorem proj_zeroBranchPoint (x : unitInterval) : proj (zeroBranchPoint x) = x := rfl

/-- The positive part of the closed unit interval. -/
def positiveBaseSlice : Set (unitInterval) :=
  { x | 0 < (x : ℝ) }

/-- The fixed `n`th branch above the positive part of the base. -/
def positiveBranchSlice (n : ℕ) : Set BranchingInterval :=
  { z | 0 < (proj z : ℝ) ∧ z.1.2 = n }

/-- The neighborhood of `0` consisting of base points strictly below `1 / 2`. -/
def zeroBaseSlice : Set (unitInterval) :=
  { x | (x : ℝ) < (1 / 2 : ℝ) }

/-- The part of branch `0` whose base coordinate is strictly below `1 / 2`. -/
def zeroBranchSlice : Set BranchingInterval :=
  { z | (proj z : ℝ) < (1 / 2 : ℝ) ∧ z.1.2 = 0 }

/-- A positive base point supports every branch index. -/
private theorem positiveBaseSupportsBranch (n : ℕ) {x : unitInterval}
    (hx : 0 < (x : ℝ)) : ((x : ℝ) = 0 → n = 0) := by
  -- A positive base point cannot satisfy the branch-collapsing condition at `0`.
  intro hx0
  linarith

/-- Insert a strictly positive base point on branch `n`. -/
def positiveBranchPoint (n : ℕ)
    (x : { x : unitInterval | x ∈ positiveBaseSlice }) : BranchingInterval :=
  ⟨⟨x.1, n⟩, by exact positiveBaseSupportsBranch n x.2⟩

/-- Projecting a positive lift on any branch recovers its base point. -/
@[simp] theorem proj_positiveBranchPoint (n : ℕ) (x : positiveBaseSlice) :
    proj (positiveBranchPoint n x) = x.1 := rfl

/-- The branching projection is continuous. -/
theorem continuous_proj : Continuous proj := by
  change Continuous (fun z : BranchingInterval ↦ z.1.1)
  fun_prop

/-- The branch index is a continuous map to the discrete space `ℕ`. -/
theorem continuous_branchIndex : Continuous fun z : BranchingInterval ↦ z.1.2 := by
  fun_prop

/-- The positive base slice is open in the closed interval. -/
theorem isOpen_positiveBaseSlice : IsOpen positiveBaseSlice := by
  exact isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_subtype_val

/-- The base slice strictly below `1 / 2` is open in the closed unit interval. -/
theorem isOpen_zeroBaseSlice : IsOpen zeroBaseSlice := by
  simpa [zeroBaseSlice] using isOpen_lt continuous_subtype_val continuous_const

/-- Each positive branch slice is open in the branching interval. -/
theorem isOpen_positiveBranchSlice (n : ℕ) : IsOpen (positiveBranchSlice n) := by
  have hpos : IsOpen { z : BranchingInterval | 0 < (proj z : ℝ) } := by
    simpa [positiveBaseSlice] using
      isOpen_positiveBaseSlice.preimage continuous_proj
  have hbranch : IsOpen { z : BranchingInterval | z.1.2 = n } := by
    exact (isOpen_discrete ({n} : Set ℕ)).preimage continuous_branchIndex
  simpa [positiveBranchSlice, Set.setOf_and] using hpos.inter hbranch

/-- The part of branch `0` lying strictly below `1 / 2` is open in the branching interval. -/
theorem isOpen_zeroBranchSlice : IsOpen zeroBranchSlice := by
  have hsmall :
      IsOpen { z : BranchingInterval | (proj z : ℝ) < (1 / 2 : ℝ) } := by
    simpa [zeroBaseSlice] using
      isOpen_zeroBaseSlice.preimage continuous_proj
  have hbranch : IsOpen { z : BranchingInterval | z.1.2 = 0 } := by
    exact (isOpen_discrete ({0} : Set ℕ)).preimage continuous_branchIndex
  simpa [zeroBranchSlice, Set.setOf_and] using hsmall.inter hbranch

/-- On a fixed positive branch, the projection is an open embedding. -/
theorem isOpenEmbedding_proj_positiveBranchSlice (n : ℕ) :
    Topology.IsOpenEmbedding ((positiveBranchSlice n).restrict proj) := by
  let e : { z : BranchingInterval | z ∈ positiveBranchSlice n } ≃ₜ
      { x : unitInterval | x ∈ positiveBaseSlice } :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨proj z.1, z.2.1⟩
          invFun := fun x ↦
            ⟨positiveBranchPoint n x, ⟨x.2, rfl⟩⟩
          left_inv := by
            -- Reinsert the same base point into the same branch.
            rintro ⟨z, hz⟩
            apply Subtype.ext
            apply Subtype.ext
            rcases z with ⟨⟨x, m⟩, hz0⟩
            exact Prod.ext rfl hz.2.symm
          right_inv := by
            -- Forgetting and then reinserting the branch does nothing on the base slice.
            intro x
            apply Subtype.ext
            rfl }
      continuous_toFun := by
        -- The forward map just forgets the fixed branch coordinate.
        exact Continuous.subtype_mk
          (by
            change Continuous
              (fun z : { z : BranchingInterval | z ∈ positiveBranchSlice n } ↦ z.1.1.1)
            fun_prop)
          (fun z ↦ z.2.1)
      continuous_invFun := by
        -- The inverse continuously reinserts the constant branch index.
        exact Continuous.subtype_mk
          (Continuous.subtype_mk
            (by
              fun_prop)
            (fun x ↦ positiveBaseSupportsBranch n x.2))
          (fun x ↦ ⟨x.2, rfl⟩) }
  -- Compose the branchwise homeomorphism with the open inclusion of the positive base slice.
  exact (isOpen_positiveBaseSlice.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

/-- Below `1 / 2`, branch `0` projects by an open embedding into the closed unit interval. -/
theorem isOpenEmbedding_proj_zeroBranchSlice :
    Topology.IsOpenEmbedding (zeroBranchSlice.restrict proj) := by
  let e : { z : BranchingInterval | z ∈ zeroBranchSlice } ≃ₜ
      { x : unitInterval | x ∈ zeroBaseSlice } :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨proj z.1, z.2.1⟩
          invFun := fun x ↦
            ⟨zeroBranchPoint x.1, ⟨x.2, rfl⟩⟩
          left_inv := by
            -- Over this neighborhood the branch index is forced to be `0`.
            rintro ⟨z, hz⟩
            apply Subtype.ext
            apply Subtype.ext
            rcases z with ⟨⟨x, m⟩, hz0⟩
            exact Prod.ext rfl hz.2.symm
          right_inv := by
            -- Forgetting and then reinserting the zero branch fixes the base point.
            intro x
            apply Subtype.ext
            rfl }
      continuous_toFun := by
        -- The forward map again forgets the branch coordinate.
        exact Continuous.subtype_mk
          (by
            change Continuous (fun z : { z : BranchingInterval | z ∈ zeroBranchSlice } ↦ z.1.1.1)
            fun_prop)
          (fun z ↦ z.2.1)
      continuous_invFun := by
        -- The inverse continuously inserts the constant zero branch.
        exact Continuous.subtype_mk
          (Continuous.subtype_mk
            (by
              fun_prop)
            (fun _ ↦ fun _ ↦ rfl))
          (fun x ↦ ⟨x.2, rfl⟩) }
  -- The chart identifies the zero branch neighborhood with an open base neighborhood.
  exact (isOpen_zeroBaseSlice.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

/-- Every open neighborhood of `0` in `[0,1]` contains a positive
point. -/
private theorem exists_pos_mem_of_isOpen_zero
    {V : Set (unitInterval)} (hVOpen : IsOpen V) (hzV : (0 : unitInterval) ∈ V) :
    ∃ y : unitInterval, 0 < (y : ℝ) ∧ y ∈ V := by
  -- Move from openness at `0` to a metric ball around the endpoint.
  have hVnhds : V ∈ nhds (0 : unitInterval) := hVOpen.mem_nhds hzV
  rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hεpos, hεsub⟩
  let y : unitInterval := ⟨min (ε / 2) (1 / 2), by
    constructor
    · have hy_nonneg : 0 ≤ min (ε / 2) (1 / 2) := by
        apply le_min
        · linarith
        · norm_num
      simpa using hy_nonneg
    · have hy_le_half : min (ε / 2) (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
      linarith⟩
  have hypos : 0 < (y : ℝ) := by
    -- Choosing the smaller of `ε / 2` and `1 / 2` keeps us positive and inside the interval.
    dsimp [y]
    apply lt_min
    · linarith
    · norm_num
  have hylt : (y : ℝ) < ε := by
    dsimp [y]
    have hmin : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  refine ⟨y, hypos, hεsub ?_⟩
  -- This chosen point lies in the radius-`ε` ball around `0`.
  change dist (y : ℝ) ((0 : unitInterval) : ℝ) < ε
  rw [show ((0 : unitInterval) : ℝ) = 0 by rfl, Real.dist_eq]
  have hy_nonneg : 0 ≤ (y : ℝ) := y.2.1
  simp [abs_of_nonneg hy_nonneg, hylt]

/-- The fiber over `0` is subsingleton. Its point is the lift on branch `0`. -/
theorem subsingleton_fiber_zero :
    Subsingleton (proj ⁻¹' ({(0 : unitInterval)} : Set (unitInterval))) := by
  refine ⟨?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  apply Subtype.ext
  -- Both lifts have first coordinate `0`, hence their branch indices are forced to be `0`.
  have ha0 : ((a.1.1 : unitInterval) : ℝ) = 0 := by
    exact congrArg (fun x : unitInterval ↦ (x : ℝ)) ha
  have hb0 : ((b.1.1 : unitInterval) : ℝ) = 0 := by
    exact congrArg (fun x : unitInterval ↦ (x : ℝ)) hb
  have haBranch : a.1.2 = 0 := a.2 ha0
  have hbBranch : b.1.2 = 0 := b.2 hb0
  exact Prod.ext (ha.trans hb.symm) (haBranch.trans hbBranch.symm)

/-- Every positive base point has two distinct lifts. -/
theorem exists_ne_lifts_of_pos (y : unitInterval)
    (hy : 0 < (y : ℝ)) :
    ∃ a b : proj ⁻¹' ({y} : Set (unitInterval)), a ≠ b := by
  let yPos : { x : unitInterval | x ∈ positiveBaseSlice } := ⟨y, hy⟩
  -- Take one lift on the zero branch and another on branch `1`.
  refine ⟨⟨zeroBranchPoint y, rfl⟩, ⟨positiveBranchPoint 1 yPos, rfl⟩, ?_⟩
  intro hEq
  -- Distinct branch indices force the two lifts to be different.
  have hUnderlying := Subtype.ext_iff.mp hEq
  have hNat : 0 = 1 := by
    simpa [zeroBranchPoint, positiveBranchPoint, yPos] using
      congrArg (fun z : BranchingInterval ↦ z.1.2) hUnderlying
  exact Nat.zero_ne_one hNat

/-- The branching interval projection is surjective onto the closed unit interval. -/
-- Proof sketch: send `0` to the distinguished point lying over `0`, and send every positive
-- `x ∈ [0,1]` to the point on the `0`th branch with first coordinate `x`.
theorem surjective_proj :
    Function.Surjective proj := by
  -- Every base point has a canonical lift on branch `0`.
  intro y
  exact ⟨zeroBranchPoint y, rfl⟩

/-- The branching interval projection is a local homeomorphism. -/
-- Proof sketch: away from `0`, restrict to a neighborhood inside a single branch `{n}`; at the
-- distinguished point over `0`, use the `0`th branch together with the relative topology on
-- `[0,1]` to obtain a neighborhood homeomorphic to an interval in the base.
theorem isLocalHomeomorph_proj :
    IsLocalHomeomorph proj := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  by_cases hzpos : 0 < (proj z : ℝ)
  · -- Away from `0`, stay inside the unique branch already containing `z`.
    refine ⟨positiveBranchSlice z.1.2, ?_, ?_⟩
    · exact (isOpen_positiveBranchSlice z.1.2).mem_nhds ⟨hzpos, rfl⟩
    · exact isOpenEmbedding_proj_positiveBranchSlice z.1.2
  · -- At `0`, the branching relation forces us onto branch `0`.
    have hznonneg : 0 ≤ (proj z : ℝ) := z.1.1.2.1
    have hzzero : (proj z : ℝ) = 0 := by
      linarith
    have hzbranch : z.1.2 = 0 := z.2 hzzero
    refine ⟨zeroBranchSlice, ?_, ?_⟩
    · refine isOpen_zeroBranchSlice.mem_nhds ?_
      refine ⟨?_, hzbranch⟩
      simp [hzzero]
    · exact isOpenEmbedding_proj_zeroBranchSlice

/-- The branching interval projection is not a path-connected covering map. Every neighborhood
of `0` contains a positive point with two distinct lifts, while the fiber over `0` is a singleton. -/
-- Proof sketch: every neighborhood of `0` in `[0,1]` contains positive points. Over `0` the fiber
-- is a singleton, while over every positive point the fiber is countably infinite, so no
-- neighborhood of `0` can be evenly covered with a fixed discrete fiber.
theorem not_isPathConnectedCoveringMap_proj :
    ¬ IsPathConnectedCoveringMap proj := by
  intro hp
  rcases hp.2 (0 : unitInterval) with ⟨_hdisc, V, hzV, hVOpen, _hVPath, _hpre, H, hH⟩
  -- Any open neighborhood of `0` in the base contains a positive point.
  obtain ⟨y, hypos, hyV⟩ := exists_pos_mem_of_isOpen_zero hVOpen hzV
  obtain ⟨a, b, hab⟩ := exists_ne_lifts_of_pos y hypos
  have haV : proj a.1 ∈ V := by
    rw [a.2]
    exact hyV
  have hbV : proj b.1 ∈ V := by
    rw [b.2]
    exact hyV
  let aV : proj ⁻¹' V := ⟨a.1, haV⟩
  let bV : proj ⁻¹' V := ⟨b.1, hbV⟩
  have hzeroSub :
      Subsingleton (proj ⁻¹' ({(0 : unitInterval)} : Set (unitInterval))) :=
    subsingleton_fiber_zero
  have hImages : H aV = H bV := by
    apply Prod.ext
    · -- The chart sends both lifts to the same base point `y`.
      apply Subtype.ext
      rw [hH aV, hH bV]
      rw [a.2, b.2]
    · -- The fiber coordinate over `0` is unique.
      exact hzeroSub.elim _ _
  have hEqV : aV = bV := H.injective hImages
  have hEq : a = b := by
    -- Forget the ambient neighborhood restriction to recover equality in the fiber over `y`.
    apply Subtype.ext
    exact congrArg (fun x : proj ⁻¹' V ↦ x.1) hEqV
  exact hab hEq

end BranchingInterval
