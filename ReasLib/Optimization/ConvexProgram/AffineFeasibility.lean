/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Optimization.ConvexProgram.Perturbation
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

import ReasLib.LinearAlgebra.AffineMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine feasibility in convex programs

Global affine representatives agree with the affine inequalities and equalities
on the constraint set. Their feasible set is convex, and a feasible point that
is strict on the nonaffine inequalities guarantees a point in its relative
interior.

Each equality is also represented by two opposite affine inequalities. Together
with the original affine inequalities they form a family that is nonpositive
throughout the affine-feasible set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970).
-/

public section

open scoped BigOperators Pointwise

namespace BookOrdinaryConvexProgram

/-- An index outside the nonaffine set admits a global affine representative on the constraint set. -/
lemma exists_affineInequalityRepresentative
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {i : Fin r}
    (hi : i ∉ P.nonaffineInequalityIndices) :
    ∃ a : (Fin n → ℝ) →ᵃ[ℝ] ℝ, Set.EqOn (P.inequalityConstraint i) a P.constraintSet := by
  -- Leaving the nonaffine block means exactly that the corresponding inequality is affine on the
  -- ambient constraint set.
  by_contra hNotAffine
  exact hi hNotAffine

/-- The chosen global affine representative of an inequality that is affine on the constraint set. -/
@[expose] noncomputable def affineInequalityRepresentative
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}) :
    (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  Classical.choose
    (exists_affineInequalityRepresentative P i.2)

/-- An affine inequality agrees with its representative on the constraint set. -/
lemma affineInequalityRepresentative_eqOn
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}) :
    Set.EqOn (P.inequalityConstraint i.1)
      (affineInequalityRepresentative P i) P.constraintSet := by
  -- The chosen representative was defined precisely from the affine witness above.
  exact Classical.choose_spec
    (exists_affineInequalityRepresentative P i.2)

/-- The chosen global affine representative of an equality constraint. -/
@[expose] noncomputable def equalityConstraintRepresentative
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (j : Fin (m - r)) :
    (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  Classical.choose (P.equalityConstraint_affineOn j)

/-- An equality constraint agrees with its representative on the constraint set. -/
lemma equalityConstraintRepresentative_eqOn
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (j : Fin (m - r)) :
    Set.EqOn (P.equalityConstraint j)
      (equalityConstraintRepresentative P j) P.constraintSet := by
  -- This is the defining property of the chosen affine equality representative.
  exact Classical.choose_spec (P.equalityConstraint_affineOn j)

lemma exists_strict_nonaffine_with_affineWitness
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ x : Fin n → ℝ,
      x ∈ P.constraintSet ∧
        (∀ i ∈ P.nonaffineInequalityIndices, P.inequalityConstraint i x < 0) ∧
          (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            affineInequalityRepresentative P i x ≤ 0) ∧
              (∀ j : Fin (m - r),
                equalityConstraintRepresentative P j x = 0) := by
  rcases
      BookOrdinaryConvexProgram.exists_feasible_split_of_strict_nonaffine
        P hstrict_feasible with
    ⟨x, hxC, hstrict, hweak, heq⟩
  refine ⟨x, hxC, hstrict, ?_, ?_⟩
  · intro i
    -- On `P.constraintSet`, the chosen affine representative equals the original affine
    -- inequality, so the weak feasible inequality transfers unchanged.
    have hEq :
        P.inequalityConstraint i.1 x =
          affineInequalityRepresentative P i x :=
      affineInequalityRepresentative_eqOn P i hxC
    simpa [hEq] using hweak i.1
  · intro j
    -- The equality representative also agrees with the original equality constraint on `C`.
    have hEq :
        P.equalityConstraint j x =
          equalityConstraintRepresentative P j x :=
      equalityConstraintRepresentative_eqOn P j hxC
    simpa [hEq] using heq j

/-- The part of the constraint set satisfying the affine inequalities and all equalities. -/
@[expose] noncomputable def affineFeasibleSet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    x ∈ P.constraintSet ∧
      (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
        affineInequalityRepresentative P i x ≤ 0) ∧
        (∀ j : Fin (m - r),
          equalityConstraintRepresentative P j x = 0)}

/-- The affine-feasible slice is convex. -/
lemma convex_affineFeasibleSet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    Convex ℝ (affineFeasibleSet P) := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨?_, ?_, ?_⟩
  · -- The ambient constraint set is already convex in the program data.
    exact P.convex_constraintSet hx.1 hy.1 hα hβ hαβ
  · intro i
    -- Affine representatives preserve convex combinations, so weak inequalities remain weak.
    have hcombo :
        affineInequalityRepresentative P i (α • x + β • y) =
          α * affineInequalityRepresentative P i x +
            β * affineInequalityRepresentative P i y := by
      simpa [smul_eq_mul] using
        (Convex.combo_affine_apply
          (x := x) (y := y) (a := α) (b := β)
          (f := affineInequalityRepresentative P i) hαβ)
    rw [hcombo]
    nlinarith [hx.2.1 i, hy.2.1 i]
  · intro j
    -- The affine equality representatives still vanish on convex combinations.
    have hcombo :
        equalityConstraintRepresentative P j (α • x + β • y) =
          α * equalityConstraintRepresentative P j x +
            β * equalityConstraintRepresentative P j y := by
      simpa [smul_eq_mul] using
        (Convex.combo_affine_apply
          (x := x) (y := y) (a := α) (b := β)
          (f := equalityConstraintRepresentative P j) hαβ)
    rw [hcombo, hx.2.2 j, hy.2.2 j]
    ring

/-- A point strictly feasible for the nonaffine constraints witnesses nonemptiness of the affine slice. -/
lemma affineFeasibleSet_nonempty_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    (affineFeasibleSet P).Nonempty := by
  rcases
      exists_strict_nonaffine_with_affineWitness
        P hstrict_feasible with
    ⟨x, hxC, _hstrict, hAffine, hEq⟩
  -- Reuse the same witness after dropping the strict nonaffine inequalities from the data.
  exact ⟨x, hxC, hAffine, hEq⟩

lemma exists_affineFeasibleSet_ri_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ x : Fin n → ℝ,
      x ∈ euclideanRelativeInterior_fin n
        (affineFeasibleSet P) ∧
        x ∈ P.constraintSet ∧
          (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            affineInequalityRepresentative P i x ≤ 0) ∧
            (∀ j : Fin (m - r),
              equalityConstraintRepresentative P j x = 0) := by
  have hne : (euclideanRelativeInterior_fin n (affineFeasibleSet P)).Nonempty := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact (affineFeasibleSet_nonempty_of_strict_nonaffine P hstrict_feasible).intrinsicInterior
      (convex_affineFeasibleSet P)
  obtain ⟨x, hxri⟩ := hne
  have hxSelected :
      x ∈ affineFeasibleSet P :=
    intrinsicInterior_subset (euclideanRelativeInterior_fin_eq_intrinsicInterior n _ ▸ hxri)
  -- Unpack the selected-slice relative-interior witness into the ambient-set data used later.
  exact ⟨x, hxri, hxSelected.1, hxSelected.2.1, hxSelected.2.2⟩

/-- The affine representatives give a membership criterion for the affine-feasible slice. -/
lemma mem_affineFeasibleSet_of_affineWitness
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {x : Fin n → ℝ}
    (hx :
      x ∈ P.constraintSet ∧
        (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
          affineInequalityRepresentative P i x ≤ 0) ∧
          (∀ j : Fin (m - r),
            equalityConstraintRepresentative P j x = 0)) :
    x ∈ affineFeasibleSet P := by
  -- This helper just repackages the ambient affine witness into the absorbed feasible-slice
  -- predicate used by the selected-support reduction.
  exact hx

/-- A point satisfying the affine block witnesses nonemptiness of the affine-feasible slice. -/
lemma affineFeasibleSet_nonempty_of_affineWitness
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hselected_affine_feasible :
      ∃ x : Fin n → ℝ,
        x ∈ P.constraintSet ∧
          (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            affineInequalityRepresentative P i x ≤ 0) ∧
            (∀ j : Fin (m - r),
              equalityConstraintRepresentative P j x = 0)) :
    (affineFeasibleSet P).Nonempty := by
  rcases hselected_affine_feasible with ⟨x, hxC, hAffine, hEq⟩
  -- The same ambient witness is already a point of the absorbed affine/equality slice.
  exact ⟨x,
    mem_affineFeasibleSet_of_affineWitness
      P ⟨hxC, hAffine, hEq⟩⟩

/-- Indices for affine inequalities and the two signed copies of the equality constraints. -/
abbrev AffineFeasibilityIndex
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) : Type :=
  Sum {i : Fin r // i ∉ P.nonaffineInequalityIndices}
    (Sum (Fin (m - r)) (Fin (m - r)))

/-- The affine constraints with each equality represented by two opposite inequalities. -/
@[expose] noncomputable def affineFeasibilityFamily
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    AffineFeasibilityIndex P → (Fin n → ℝ) → ℝ :=
  fun j x ↦
    match j with
    | Sum.inl i => affineInequalityRepresentative P i x
    | Sum.inr (Sum.inl q) => equalityConstraintRepresentative P q x
    | Sum.inr (Sum.inr q) => -equalityConstraintRepresentative P q x

/-- Each member of the signed affine family is represented by an affine map. -/
lemma affineFeasibilityFamily_isAffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (j : AffineFeasibilityIndex P) :
    ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      affineFeasibilityFamily P j = g := by
  -- Each branch of the combined family is one of the already chosen affine representatives.
  cases j with
  | inl i =>
      refine ⟨affineInequalityRepresentative P i, ?_⟩
      ext x
      simp [affineFeasibilityFamily]
  | inr s =>
      cases s with
      | inl q =>
          refine ⟨equalityConstraintRepresentative P q, ?_⟩
          ext x
          simp [affineFeasibilityFamily]
      | inr q =>
          refine ⟨-equalityConstraintRepresentative P q, ?_⟩
          ext x
          simp [affineFeasibilityFamily]

/-- The signed affine constraints are nonpositive throughout the affine-feasible slice. -/
lemma affineFeasibilityFamily_nonpos_of_mem
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {x : Fin n → ℝ}
    (hx : x ∈ affineFeasibleSet P) :
    ∀ j : AffineFeasibilityIndex P,
      affineFeasibilityFamily P j x ≤ 0 := by
  rcases hx with ⟨_hxC, hAffine, hEq⟩
  intro j
  -- Unpack the branch index and read off the corresponding stored inequality or equality.
  cases j with
  | inl i =>
      simpa [affineFeasibilityFamily] using hAffine i
  | inr s =>
      cases s with
      | inl q =>
          simpa [affineFeasibilityFamily, hEq q]
      | inr q =>
          simp [affineFeasibilityFamily, hEq q]

/-- A relative-interior witness of the affine slice satisfies the signed affine constraints. -/
lemma exists_ri_with_affineFeasibilityFamily_nonpos
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hri_selected :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n
          (affineFeasibleSet P) ∧
          x ∈ P.constraintSet ∧
            (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              affineInequalityRepresentative P i x ≤ 0) ∧
              (∀ j : Fin (m - r),
                equalityConstraintRepresentative P j x = 0)) :
    ∃ x : Fin n → ℝ,
      x ∈ euclideanRelativeInterior_fin n
        (affineFeasibleSet P) ∧
        ∀ j : AffineFeasibilityIndex P,
          affineFeasibilityFamily P j x ≤ 0 := by
  rcases hri_selected with ⟨x, hxri, hxC, hAffine, hEq⟩
  have hxSelected : x ∈ affineFeasibleSet P := by
    -- Repackage the stored ambient witness as a point of the absorbed selected slice.
    exact ⟨hxC, hAffine, hEq⟩
  refine ⟨x, hxri, ?_⟩
  -- The selected-slice witness satisfies every branch of the combined affine family.
  exact
    affineFeasibilityFamily_nonpos_of_mem
      P hxSelected

end BookOrdinaryConvexProgram
