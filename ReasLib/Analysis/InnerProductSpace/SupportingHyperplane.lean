/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.InnerProductSpace.Hyperplane
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Supporting hyperplanes at frontier points in real inner-product spaces -/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperplane through `xbar` with normal `p` supports `S` if `S` is nonempty,
`xbar` lies on its frontier, `p` is nonzero, and `S` lies entirely on one closed side. -/
def IsSupportingHyperplaneAt (S : Set E) (xbar p : E) : Prop :=
  S.Nonempty ∧
    xbar ∈ frontier S ∧
      p ≠ 0 ∧
        (S ⊆ upperHalfSpace p ⟪p, xbar⟫ ∨ S ⊆ halfSpace p ⟪p, xbar⟫)

/-- Support at `xbar` with normal `p` is equivalent to nonemptiness of `S`, frontier
membership of `xbar`, nonzeroness of `p`, and containment in one of the two closed half-spaces. -/
theorem isSupportingHyperplaneAt_iff (S : Set E) (xbar p : E) :
    IsSupportingHyperplaneAt S xbar p ↔
      S.Nonempty ∧
        xbar ∈ frontier S ∧
          p ≠ 0 ∧
            (S ⊆ upperHalfSpace p ⟪p, xbar⟫ ∨ S ⊆ halfSpace p ⟪p, xbar⟫) :=
  Iff.rfl

/-- For a nonempty set `S`, a frontier point `xbar`, and a nonzero normal `p`, support
means that the inner products `⟪p, x - xbar⟫` for `x ∈ S` are all nonnegative or all nonpositive. -/
theorem isSupportingHyperplaneAt_iff_halfSpace {S : Set E} {xbar p : E} :
    IsSupportingHyperplaneAt S xbar p ↔
      S.Nonempty ∧
        xbar ∈ frontier S ∧
          p ≠ 0 ∧
            (S ⊆ { x | (0 : ℝ) ≤ ⟪p, x - xbar⟫ } ∨
              S ⊆ { x | ⟪p, x - xbar⟫ ≤ (0 : ℝ) }) := by
  rw [isSupportingHyperplaneAt_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, mem_upperHalfSpace_iff, mem_halfSpace_iff,
    inner_sub_right, sub_nonneg, sub_nonpos]

/-- Support of `S` at `xbar` with normal `p` is proper if `S` is not contained in the
hyperplane through `xbar` with normal `p`. -/
def IsProperSupportingHyperplaneAt (S : Set E) (xbar p : E) : Prop :=
  IsSupportingHyperplaneAt S xbar p ∧ ¬ S ⊆ innerProductLevelSet p ⟪p, xbar⟫

/-- Proper support is equivalent to support together with failure of containment in the
inner-product level set through `xbar` with normal `p`. -/
theorem isProperSupportingHyperplaneAt_iff (S : Set E) (xbar p : E) :
    IsProperSupportingHyperplaneAt S xbar p ↔
      IsSupportingHyperplaneAt S xbar p ∧ ¬ S ⊆ innerProductLevelSet p ⟪p, xbar⟫ :=
  Iff.rfl

/-- Support at `xbar` with normal `p` is proper exactly when `S` is not contained in the set
of points whose displacement from `xbar` is orthogonal to `p`. -/
theorem isProperSupportingHyperplaneAt_iff_not_subset_setOf {S : Set E} {xbar p : E} :
    IsProperSupportingHyperplaneAt S xbar p ↔
      IsSupportingHyperplaneAt S xbar p ∧ ¬ S ⊆ { x | ⟪p, x - xbar⟫ = (0 : ℝ) } := by
  rw [isProperSupportingHyperplaneAt_iff, innerProductLevelSet_eq_setOf_sub_eq_zero]

/-- For a convex set with nonempty interior, Hahn–Banach separation and Riesz representation
give a nonzero normal at each frontier point. Continuity extends the upper bound on the inner
product from the set to its closure. -/
private lemma exists_supporting_normal_of_nonempty_interior [FiniteDimensional ℝ E]
    (S : Set E) (hS_convex : Convex ℝ S) (xbar : E) (hxbar : xbar ∈ frontier S)
    (hSint : (interior S).Nonempty) :
    ∃ p : E, p ≠ 0 ∧ closure S ⊆ halfSpace p ⟪p, xbar⟫ := by
  have hxbar_not_mem_interior : xbar ∉ interior S := by
    rw [frontier, mem_sdiff] at hxbar
    exact hxbar.2
  obtain ⟨f, hfne, hS_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hS_convex hxbar_not_mem_interior hSint
  let p : E := (InnerProductSpace.toDual ℝ E).symm f
  have hp : p ≠ 0 := by
    intro hp
    apply hfne
    simpa [p] using congrArg (InnerProductSpace.toDual ℝ E) hp
  refine ⟨p, hp, closure_minimal ?_ ?_⟩
  · intro x hx
    apply mem_halfSpace_iff.mpr
    simpa only [p, InnerProductSpace.toDual_symm_apply] using hS_le x hx
  · rw [halfSpace_eq_preimage_innerSLFlip]
    exact isClosed_Iic.preimage (innerSLFlip ℝ p).continuous

/-- In finite dimensions the affine span of `S` is closed, so it contains the closure of `S`. -/
private lemma closure_subset_affineSpan [FiniteDimensional ℝ E] (S : Set E) :
    closure S ⊆ affineSpan ℝ S := by
  exact closure_minimal (subset_affineSpan ℝ S) (AffineSubspace.closed_of_finiteDimensional _)

/-- A convex set with empty interior in a finite-dimensional real inner product space has
proper affine span. Its closure lies in a hyperplane through each frontier point, and hence
in the corresponding closed lower half-space. -/
private lemma exists_supporting_normal_of_empty_interior [FiniteDimensional ℝ E]
    (S : Set E) (hS_convex : Convex ℝ S) (xbar : E) (hxbar : xbar ∈ frontier S)
    (hSint_empty : ¬ (interior S).Nonempty) :
    ∃ p : E, p ≠ 0 ∧ closure S ⊆ halfSpace p ⟪p, xbar⟫ := by
  have hxbar_closure : xbar ∈ closure S := frontier_subset_closure hxbar
  have hxbar_affineSpan : xbar ∈ affineSpan ℝ S := closure_subset_affineSpan S hxbar_closure
  have hAffine_ne_top : affineSpan ℝ S ≠ ⊤ := by
    intro hAffine_top
    apply hSint_empty
    exact (Convex.interior_nonempty_iff_affineSpan_eq_top hS_convex).2 hAffine_top
  obtain ⟨p, hp_ne_zero, hp_zero⟩ :=
    AffineSubspace.exists_nonzero_normal_of_ne_top (affineSpan ℝ S) xbar
      hxbar_affineSpan hAffine_ne_top
  refine ⟨p, hp_ne_zero, ?_⟩
  intro x hx
  have hx_affineSpan : x ∈ affineSpan ℝ S := closure_subset_affineSpan S hx
  -- Both points lie in the affine span, so their displacement is orthogonal to the normal.
  have hzero : ⟪p, x - xbar⟫ = (0 : ℝ) := hp_zero x hx_affineSpan
  have hinner : ⟪p, x⟫ = ⟪p, xbar⟫ := by
    rw [inner_sub_right, sub_eq_zero] at hzero
    exact hzero
  exact mem_halfSpace_iff.mpr hinner.le

/-- At a frontier point `xbar` of a convex set `S` in a finite-dimensional real inner product
space, there is a nonzero normal `p` with `⟪p, x⟫ ≤ ⟪p, xbar⟫` for every `x ∈ closure S`. -/
theorem exists_supporting_normal_on_closure [FiniteDimensional ℝ E]
    (S : Set E) (hS_convex : Convex ℝ S) (xbar : E) (hxbar : xbar ∈ frontier S) :
    ∃ p : E, p ≠ 0 ∧ closure S ⊆ halfSpace p ⟪p, xbar⟫ := by
  by_cases hSint : (interior S).Nonempty
  · exact exists_supporting_normal_of_nonempty_interior S hS_convex xbar hxbar hSint
  · exact exists_supporting_normal_of_empty_interior S hS_convex xbar hxbar hSint

/-- Every frontier point of a convex set in a finite-dimensional real inner product space
admits a supporting hyperplane. Frontier membership already implies that the set is nonempty. -/
theorem exists_supportingHyperplaneAt [FiniteDimensional ℝ E]
    (S : Set E) (hS_convex : Convex ℝ S) (xbar : E) (hxbar : xbar ∈ frontier S) :
    ∃ p : E, IsSupportingHyperplaneAt S xbar p := by
  obtain ⟨p, hp, hp_closure⟩ := exists_supporting_normal_on_closure S hS_convex xbar hxbar
  have hS_nonempty : S.Nonempty := by
    have hxbar_closure : xbar ∈ closure S := frontier_subset_closure hxbar
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    simp [hS_empty] at hxbar_closure
  refine ⟨p, ?_⟩
  rw [isSupportingHyperplaneAt_iff]
  exact ⟨hS_nonempty, hxbar, hp, Or.inr (subset_trans subset_closure hp_closure)⟩

end InnerProductSpace
