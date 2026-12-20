/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Truncated Sherali–Adams moments

For a subset of the coordinates of size at most `t + 1`, the moment coordinate is
the product of those entries. Higher-degree coordinates are set to zero. The module
defines the lift as the convex hull of these moment vectors over the binary points
of a set `P`.

The lifted coordinates lie in `[0, 1]` and decrease under inclusion of the index sets.
A coordinate vanishes when no point of `P` has every indexed entry equal to one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

public section

open scoped BigOperators

namespace SheraliAdams

variable {n : ℕ}

/-- The degree-`t + 1` truncated Sherali-Adams moment vector attached to `x`. Coordinates indexed
by larger subsets are set to `0`. -/
@[expose] def momentVector (t : ℕ) (x : Fin n → ℝ) : Finset (Fin n) → ℝ :=
  fun I ↦ if I.card ≤ t + 1 then I.prod x else 0

/-- On subsets of size at most `t + 1`, `momentVector t x` agrees with the monomial
`∏ i ∈ I, x i`. -/
theorem momentVector_apply_of_card_le
    {t : ℕ} {x : Fin n → ℝ} {I : Finset (Fin n)} (hI : I.card ≤ t + 1) :
    momentVector t x I = I.prod x := by
  simp [momentVector, hI]

/-- On subsets of size greater than `t + 1`, `momentVector t x` vanishes. -/
theorem momentVector_apply_of_card_gt
    {t : ℕ} {x : Fin n → ℝ} {I : Finset (Fin n)} (hI : t + 1 < I.card) :
    momentVector t x I = 0 := by
  simp [momentVector, Nat.not_le.mpr hI]

/-- The truncated moment vectors of the binary points of `P`. -/
@[expose] def momentVectors (P : Set (Fin n → ℝ)) (t : ℕ) :
    Set (Finset (Fin n) → ℝ) :=
  Set.range fun x : {x : Fin n → ℝ // x ∈ zero_one_points (Nat.le_refl n) P} ↦
    momentVector t x.1

/-- Membership in `momentVectors P t` means that the function is the truncated
moment vector of some binary point of `P`. -/
theorem mem_momentVectors_iff
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ} :
    y ∈ momentVectors P t ↔
      ∃ x : Fin n → ℝ,
        x ∈ zero_one_points (Nat.le_refl n) P ∧ momentVector t x = y := by
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The truncated Sherali-Adams lift `R_t` of `P`, defined as the convex hull of the
degree-`t + 1` moment vectors of the binary points of `P`. -/
@[expose] def relaxation (P : Set (Fin n → ℝ)) (t : ℕ) :
    Set (Finset (Fin n) → ℝ) :=
  convexHull ℝ (momentVectors P t)

/-- The Sherali-Adams relaxation is definitionally the convex hull of the truncated moment vectors
of the binary points of `P`. -/
theorem relaxation_def
    (P : Set (Fin n → ℝ)) (t : ℕ) :
    relaxation P t = convexHull ℝ (momentVectors P t) :=
  rfl

/-- Membership in `relaxation P t` unfolds to membership in the convex hull of the truncated moment
vectors of the binary points of `P`. -/
theorem mem_relaxation_iff
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ} :
    y ∈ relaxation P t ↔
      y ∈ convexHull ℝ (momentVectors P t) :=
  Iff.rfl

/-- Every truncated moment vector of a binary point of `P` lies in `relaxation P t`. -/
theorem momentVectors_subset_relaxation
    (P : Set (Fin n → ℝ)) (t : ℕ) :
    momentVectors P t ⊆ relaxation P t :=
  subset_convexHull ℝ (momentVectors P t)

/-- The truncated moment vector of a binary point of `P` belongs to `relaxation P t`. -/
theorem momentVector_mem_relaxation
    {P : Set (Fin n → ℝ)} {t : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ zero_one_points (Nat.le_refl n) P) :
    momentVector t x ∈ relaxation P t :=
  momentVectors_subset_relaxation P t ⟨⟨x, hx⟩, rfl⟩

/-- On a binary point of `P`, a retained Sherali-Adams moment coordinate is `1` if all variables
in the index set are `1`, and `0` otherwise. -/
lemma momentVector_apply_eq_indicator
    {P : Set (Fin n → ℝ)} {t : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ zero_one_points (Nat.le_refl n) P) {I : Finset (Fin n)}
    (hI : I.card ≤ t + 1) :
    momentVector t x I = if ∀ i ∈ I, x i = 1 then 1 else 0 := by
  classical
  -- First reduce the truncated coordinate to the product of the binary coordinates on `I`.
  rw [momentVector_apply_of_card_le hI]
  rw [mem_zero_one_points_iff (Nat.le_refl n) P x] at hx
  rcases hx with ⟨_, hx01raw⟩
  have hx01 : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    simpa using hx01raw
  -- A product of binary scalars is `1` exactly when every factor is `1`, and otherwise it is `0`.
  have hprodIndicator :
      ∀ K : Finset (Fin n), K.prod x = if ∀ i ∈ K, x i = 1 then 1 else 0 := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        simp
    | @insert a s ha hs =>
        have hxa01 : x a = 0 ∨ x a = 1 := hx01 a
        by_cases hxa1 : x a = 1
        · simp [Finset.prod_insert, ha, hxa1, hs]
        · have hxa0 : x a = 0 := by
            rcases hxa01 with hxa0 | hxa1'
            · exact hxa0
            · exact False.elim (hxa1 hxa1')
          simp [Finset.prod_insert, ha, hxa0, hs]
  exact hprodIndicator I

/-- Every Sherali-Adams generator has a nonnegative coordinate at `I` when `I.card ≤ t + 1`. -/
lemma momentVectors_subset_coordinate_nonneg
    {P : Set (Fin n → ℝ)} {t : ℕ} {I : Finset (Fin n)} (hI : I.card ≤ t + 1) :
    momentVectors P t ⊆ {y : Finset (Fin n) → ℝ | 0 ≤ y I} := by
  intro y hy
  rcases (mem_momentVectors_iff.mp hy) with ⟨x, hx, rfl⟩
  -- The generator coordinate is an indicator, hence either `0` or `1`.
  dsimp
  rw [momentVector_apply_eq_indicator hx hI]
  by_cases hAll : ∀ i ∈ I, x i = 1
  · rw [ite_eq_left hAll]
    norm_num
  · rw [ite_eq_right hAll]

/-- Every Sherali-Adams generator satisfies `y I ≤ y J` when `J ⊆ I` and `I.card ≤ t + 1`. -/
lemma momentVectors_subset_coordinate_le_of_subset
    {P : Set (Fin n → ℝ)} {t : ℕ} {I J : Finset (Fin n)}
    (hJI : J ⊆ I) (hI : I.card ≤ t + 1) :
    momentVectors P t ⊆ {y : Finset (Fin n) → ℝ | y I ≤ y J} := by
  intro y hy
  rcases (mem_momentVectors_iff.mp hy) with ⟨x, hx, rfl⟩
  have hJ : J.card ≤ t + 1 := le_trans (Finset.card_le_card hJI) hI
  -- Inclusion `J ⊆ I` means the all-ones condition on `I` forces the one on `J`.
  dsimp
  rw [momentVector_apply_eq_indicator hx hI]
  rw [momentVector_apply_eq_indicator hx hJ]
  by_cases hAllI : ∀ i ∈ I, x i = 1
  · have hAllJ : ∀ j ∈ J, x j = 1 := by
      intro j hj
      exact hAllI j (hJI hj)
    rw [ite_eq_left hAllI, ite_eq_left hAllJ]
  · by_cases hAllJ : ∀ j ∈ J, x j = 1
    · rw [ite_eq_right hAllI, ite_eq_left hAllJ]
      norm_num
    · rw [ite_eq_right hAllI, ite_eq_right hAllJ]

/-- Every Sherali-Adams generator has coordinate at most `1` at `I` when `I.card ≤ t + 1`. -/
lemma momentVectors_subset_coordinate_le_one
    {P : Set (Fin n → ℝ)} {t : ℕ} {I : Finset (Fin n)} (hI : I.card ≤ t + 1) :
    momentVectors P t ⊆ {y : Finset (Fin n) → ℝ | y I ≤ 1} := by
  intro y hy
  rcases (mem_momentVectors_iff.mp hy) with ⟨x, hx, rfl⟩
  -- The same indicator rewrite bounds the coordinate above by `1`.
  dsimp
  rw [momentVector_apply_eq_indicator hx hI]
  by_cases hAll : ∀ i ∈ I, x i = 1
  · rw [ite_eq_left hAll]
  · rw [ite_eq_right hAll]
    norm_num

/-- If `I.card ≤ t + 1` and the all-ones face of `P` on `I` is empty, then every Sherali-Adams
generator has zero `I`-coordinate. -/
lemma momentVectors_subset_coordinate_zero_of_empty_face
    {P : Set (Fin n → ℝ)} {t : ℕ} {I : Finset (Fin n)} (hI : I.card ≤ t + 1)
    (hface : {x : Fin n → ℝ | x ∈ P ∧ ∀ i ∈ I, x i = 1} = (∅ : Set (Fin n → ℝ))) :
    momentVectors P t ⊆ {y : Finset (Fin n) → ℝ | y I = 0} := by
  intro y hy
  rcases (mem_momentVectors_iff.mp hy) with ⟨x, hx, rfl⟩
  have hxP : x ∈ P := (mem_zero_one_points_iff (Nat.le_refl n) P x).1 hx |>.1
  -- The all-ones branch would produce a point of the forbidden face.
  dsimp
  rw [momentVector_apply_eq_indicator hx hI]
  by_cases hAll : ∀ i ∈ I, x i = 1
  · have hFalse : False := by
      have hxFace : x ∈ ({x : Fin n → ℝ | x ∈ P ∧ ∀ i ∈ I, x i = 1} : Set (Fin n → ℝ)) :=
        ⟨hxP, hAll⟩
      simp [hface] at hxFace
    exact False.elim hFalse
  · simp [hAll]

/-- For a point `y` of the Sherali-Adams relaxation, `0 ≤ y_I` for every
`I ⊆ {1, ..., n}` with `|I| ≤ t + 1`. -/
theorem coordinate_nonneg
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ}
    (hy : y ∈ relaxation P t) {I : Finset (Fin n)} (hI : I.card ≤ t + 1) :
    0 ≤ y I := by
  -- The defining coordinate inequality holds on generators, so it holds on their convex hull.
  rw [mem_relaxation_iff] at hy
  have hconv : Convex ℝ ({z : Finset (Fin n) → ℝ | 0 ≤ z I} : Set (Finset (Fin n) → ℝ)) := by
    -- Nonnegative coordinates are preserved by convex combinations.
    intro a ha b hb u v hu hv huv
    have haI : 0 ≤ a I := ha
    have hbI : 0 ≤ b I := hb
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    nlinarith
  exact convexHull_min
    (momentVectors_subset_coordinate_nonneg (P := P) (t := t) (I := I) hI)
    hconv hy

/-- For a point `y` of the Sherali-Adams relaxation, `y_I ≤ y_J` whenever `J ⊆ I` and
`|I| ≤ t + 1`. -/
theorem coordinate_le_of_subset
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ}
    (hy : y ∈ relaxation P t) {I J : Finset (Fin n)} (hJI : J ⊆ I)
    (hI : I.card ≤ t + 1) :
    y I ≤ y J := by
  -- Convexity transfers the generator-wise coordinate order to every point of `relaxation P t`.
  rw [mem_relaxation_iff] at hy
  have hconv : Convex ℝ ({z : Finset (Fin n) → ℝ | z I ≤ z J} : Set (Finset (Fin n) → ℝ)) := by
    -- Coordinatewise inequalities are stable under affine averaging.
    intro a ha b hb u v hu hv huv
    have haIJ : a I ≤ a J := ha
    have hbIJ : b I ≤ b J := hb
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    nlinarith
  exact convexHull_min
    (momentVectors_subset_coordinate_le_of_subset (P := P) (t := t) (I := I) (J := J) hJI hI)
    hconv hy

/-- For a point `y` of the Sherali-Adams relaxation, `y_I ≤ 1` for every
`I ⊆ {1, ..., n}` with `|I| ≤ t + 1`. -/
theorem coordinate_le_one
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ}
    (hy : y ∈ relaxation P t) {I : Finset (Fin n)} (hI : I.card ≤ t + 1) :
    y I ≤ 1 := by
  -- The coordinate upper bound is likewise preserved by taking the convex hull.
  rw [mem_relaxation_iff] at hy
  have hconv : Convex ℝ ({z : Finset (Fin n) → ℝ | z I ≤ 1} : Set (Finset (Fin n) → ℝ)) := by
    -- Bounding each endpoint by `1` bounds every convex combination by `1`.
    intro a ha b hb u v hu hv huv
    have haI : a I ≤ 1 := ha
    have hbI : b I ≤ 1 := hb
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    nlinarith [huv]
  exact convexHull_min
    (momentVectors_subset_coordinate_le_one (P := P) (t := t) (I := I) hI)
    hconv hy

/-- Let `y` belong to the Sherali-Adams relaxation of `P` and let `I ⊆ {1, ..., n}` with `|I| ≤ t + 1`.
If the face `{x ∈ P : x_i = 1 for all i ∈ I}` is empty, then `y_I = 0`. -/
theorem coordinate_eq_zero_of_empty_face
    {P : Set (Fin n → ℝ)} {t : ℕ} {y : Finset (Fin n) → ℝ}
    (hy : y ∈ relaxation P t) {I : Finset (Fin n)} (hI : I.card ≤ t + 1)
    (hface : {x : Fin n → ℝ | x ∈ P ∧ ∀ i ∈ I, x i = 1} = (∅ : Set (Fin n → ℝ))) :
    y I = 0 := by
  -- Once every generator lies on the zero hyperplane, so does the whole relaxation.
  rw [mem_relaxation_iff] at hy
  have hconv : Convex ℝ ({z : Finset (Fin n) → ℝ | z I = 0} : Set (Finset (Fin n) → ℝ)) := by
    -- Equality to zero is preserved by convex combinations.
    intro a ha b hb u v hu hv huv
    have haI : a I = 0 := ha
    have hbI : b I = 0 := hb
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, haI, hbI, mul_zero,
      add_zero]
  exact convexHull_min
    (momentVectors_subset_coordinate_zero_of_empty_face
      (P := P) (t := t) (I := I) hI hface)
    hconv hy

end SheraliAdams

namespace SheraliAdamsNotation

scoped notation:max "R_{" t "}(" P ")" => SheraliAdams.relaxation P t

end SheraliAdamsNotation
