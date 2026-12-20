/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

/-!
# Ternary coordinate convexification

For one coordinate, the ternary hull is the convex hull of the slices at
`0`, `1`, and `2`. This operation can be iterated along a given coordinate
schedule, including the natural order on an initial segment. The module also
defines the points of the original set whose coordinates in a given prefix
all lie in `{0, 1, 2}`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming.TernaryConvexification

variable {n p : ℕ}

/-- The ternary coordinate hull obtained by fixing the `j`th coordinate to `0`, `1`, or `2` and
taking the convex hull of the three resulting slices. -/
@[expose] def coordinateHull
    (P : Set (Fin n → ℝ))
    (j : Fin n) : Set (Fin n → ℝ) :=
  convexHull ℝ
    (((P ∩ {x : Fin n → ℝ | x j = 0}) ∪
      (P ∩ {x : Fin n → ℝ | x j = 1})) ∪
      (P ∩ {x : Fin n → ℝ | x j = 2}))

/-- `coordinateHull P j` is definitionally the convex hull of the `x_j = 0`,
`x_j = 1`, and `x_j = 2` slices of `P`. -/
theorem coordinateHull_def
    (P : Set (Fin n → ℝ))
    (j : Fin n) :
    coordinateHull P j =
      convexHull ℝ
        (((P ∩ {x : Fin n → ℝ | x j = 0}) ∪
          (P ∩ {x : Fin n → ℝ | x j = 1})) ∪
          (P ∩ {x : Fin n → ℝ | x j = 2})) := rfl

/-- The `t`th ternary convexification of `P` along the coordinate schedule `σ`, obtained by
successively convexifying the coordinates `σ 0, …, σ (t - 1)`. -/
@[expose] def orderedIter
    (P : Set (Fin n → ℝ))
    (σ : Fin p → Fin n) :
    ∀ {t : ℕ}, t ≤ p → Set (Fin n → ℝ)
  | 0, _ => P
  | t + 1, ht =>
      coordinateHull
        (orderedIter P σ (Nat.le_of_succ_le ht))
        (σ ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)

/-- The zeroth ordered ternary convexification is `P` itself. -/
theorem orderedIter_zero
    (P : Set (Fin n → ℝ))
    (σ : Fin p → Fin n) :
    orderedIter P σ (Nat.zero_le p) = P :=
  rfl

/-- The successor ordered ternary convexification is obtained by applying the ternary coordinate
hull along the next scheduled coordinate. -/
theorem orderedIter_succ
    (P : Set (Fin n → ℝ))
    (σ : Fin p → Fin n)
    {t : ℕ}
    (ht : t + 1 ≤ p) :
    orderedIter P σ ht =
      coordinateHull
        (orderedIter P σ (Nat.le_of_succ_le ht))
        (σ ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) :=
  rfl

/-- The `t`th ternary sequential convexification of `P`, obtained by successively convexifying
along the first `t` coordinates. -/
@[expose] def sequentialIter
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    ∀ {t : ℕ}, t ≤ p → Set (Fin n → ℝ) :=
  orderedIter P (Fin.castLE hpn)

/-- The zeroth ternary sequential convexification is `P` itself. -/
theorem sequentialIter_zero
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    sequentialIter hpn P (Nat.zero_le p) = P :=
  rfl

/-- The successor ternary sequential convexification is obtained by convexifying the previous
iterate along the next coordinate. -/
theorem sequentialIter_succ
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t + 1 ≤ p) :
    sequentialIter hpn P ht =
      coordinateHull
        (sequentialIter hpn P (Nat.le_of_succ_le ht))
        (Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) :=
  rfl

/-- The points of `P` whose first `t` coordinates lie in `{0, 1, 2}`. -/
@[expose] def prefixPoints
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t ≤ p) : Set (Fin n → ℝ) :=
  {x |
    x ∈ P ∧
      ∀ j : Fin t,
        x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 0 ∨
          x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 1 ∨
            x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 2}

/-- Membership in `prefixPoints hpn P ht` means belonging to `P` and having first `t`
coordinates in `{0, 1, 2}`. -/
theorem mem_prefixPoints_iff
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t ≤ p)
    (x : Fin n → ℝ) :
    x ∈ prefixPoints hpn P ht ↔
      x ∈ P ∧
        ∀ j : Fin t,
          x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 0 ∨
            x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 1 ∨
              x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 2 :=
  Iff.rfl

/-- The set `S = {x ∈ P : x_j ∈ {0, 1, 2} for j = 1, …, p}` attached to the first `p`
coordinates. -/
@[expose] def fullPrefixPoints
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  prefixPoints hpn P (Nat.le_refl p)

/-- The prefix of length `p` gives the set of points ternary in all first `p` coordinates. -/
theorem prefixPoints_full_eq_fullPrefixPoints
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    prefixPoints hpn P (Nat.le_refl p) = fullPrefixPoints hpn P :=
  rfl

/-- If there are no distinguished ternary coordinates, then `fullPrefixPoints hpn P` is
just `P`. -/
theorem fullPrefixPoints_eq_self_of_eq_zero
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (hp0 : p = 0) :
    fullPrefixPoints hpn P = P := by
  subst p
  ext x
  simp [fullPrefixPoints, prefixPoints]

/-- Membership in `fullPrefixPoints hpn P` means belonging to `P` and having first `p`
coordinates in `{0, 1, 2}`. -/
theorem mem_fullPrefixPoints_iff
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ fullPrefixPoints hpn P ↔
      x ∈ P ∧
        ∀ j : Fin p,
          x (Fin.castLE hpn j) = 0 ∨
            x (Fin.castLE hpn j) = 1 ∨
              x (Fin.castLE hpn j) = 2 :=
  Iff.rfl

end ReasLib.Optimization.IntegerProgramming.TernaryConvexification
