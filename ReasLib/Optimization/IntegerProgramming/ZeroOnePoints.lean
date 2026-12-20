/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Binary points on selected coordinates

The prefix unit box bounds the first coordinates between zero and one.
For a given set of real vectors, binary point restrictions require entries
to be zero or one on an initial segment or on a selected subset of the prefix.
Selecting the whole prefix gives the same binary point set in both
formulations. The affine map `x ↦ (1 + x) / 2` converts sign coordinates to
binary coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 5.4.1 and 5.6.
-/

public section

variable {n p : ℕ}

/-- The unit-box constraint on the first `p` coordinates of `x ∈ ℝ^n`. -/
def prefix_unit_box
    (hpn : p ≤ n) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin p, 0 ≤ x (Fin.castLE hpn j) ∧ x (Fin.castLE hpn j) ≤ 1}

/-- Membership in `prefix_unit_box hpn` means that each of the first `p` coordinates lies in the
interval `[0, 1]`. -/
theorem mem_prefix_unit_box_iff
    (hpn : p ≤ n)
    (x : Fin n → ℝ) :
    x ∈ prefix_unit_box hpn ↔
      ∀ j : Fin p, 0 ≤ x (Fin.castLE hpn j) ∧ x (Fin.castLE hpn j) ≤ 1 :=
  Iff.rfl

/-- Membership in the two-dimensional unit box amounts to lower and upper bounds on each of the
two coordinates. -/
theorem mem_prefix_unit_box_two_iff
    (x : Fin 2 → ℝ) :
    x ∈ prefix_unit_box (Nat.le_refl 2) ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  constructor
  · intro hx
    rw [mem_prefix_unit_box_iff] at hx
    exact ⟨(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2⟩
  · rintro ⟨hx0_nonneg, hx0_le, hx1_nonneg, hx1_le⟩
    rw [mem_prefix_unit_box_iff]
    intro j
    fin_cases j
    · exact ⟨hx0_nonneg, hx0_le⟩
    · exact ⟨hx1_nonneg, hx1_le⟩

/-- Constraining every coordinate to `[0, 1]` gives the closed interval from the zero vector to
the one vector in the pointwise order. -/
theorem prefix_unit_box_full_eq_Icc :
    prefix_unit_box (Nat.le_refl n) = Set.Icc (0 : Fin n → ℝ) 1 := by
  ext x
  simp only [mem_prefix_unit_box_iff, Fin.castLE_rfl, id_eq, Set.mem_Icc, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, forall_and]

/-- The points of `P` whose first `t` coordinates are binary. -/
def prefix_binary_points
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t ≤ p) : Set (Fin n → ℝ) :=
  {x |
    x ∈ P ∧
      ∀ j : Fin t,
        x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 0 ∨
          x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 1}

/-- Membership in `prefix_binary_points hpn P ht` means belonging to `P` and having binary first
`t` coordinates. -/
theorem mem_prefix_binary_points_iff
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t ≤ p)
    (x : Fin n → ℝ) :
    x ∈ prefix_binary_points hpn P ht ↔
      x ∈ P ∧
        ∀ j : Fin t,
          x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 0 ∨
            x (Fin.castLE hpn ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = 1 :=
  Iff.rfl

/-- The set `S = {x ∈ P : x_j ∈ {0,1} for j = 1, …, p}` attached to the first `p` coordinates. -/
def zero_one_points
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  prefix_binary_points hpn P (Nat.le_refl p)

/-- The full-prefix binary-point set agrees with the specialized set
`zero_one_points`. -/
theorem prefix_binary_points_full_eq_zero_one_points
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    prefix_binary_points hpn P (Nat.le_refl p) = zero_one_points hpn P :=
  by
    apply Set.ext
    intro x
    rfl

/-- If there are no distinguished binary coordinates, then `zero_one_points hpn P` is just `P`. -/
theorem zero_one_points_eq_self_of_eq_zero
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (hp0 : p = 0) :
    zero_one_points hpn P = P := by
  subst p
  ext x
  simp [zero_one_points, prefix_binary_points]

/-- Membership in `zero_one_points hpn P` means belonging to `P` and having binary first
`p` coordinates. -/
theorem mem_zero_one_points_iff
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ zero_one_points hpn P ↔
      x ∈ P ∧
        ∀ j : Fin p, x (Fin.castLE hpn j) = 0 ∨ x (Fin.castLE hpn j) = 1 :=
  Iff.rfl

/-- The full-prefix binary points of `Set.univ` are exactly the vectors in `ℝ^n`
whose coordinates all equal `0` or `1`. -/
theorem mem_zero_one_points_univ_iff {x : Fin n → ℝ} :
    x ∈ zero_one_points (Nat.le_refl n) Set.univ ↔
      ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp [mem_zero_one_points_iff]

/-- The points of `P` whose coordinates indexed by the prefix subset `J` are binary. -/
@[expose] def binary_prefix_points_on_subset
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ))
    (J : Finset (Fin p)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ P ∧ ∀ j ∈ J, x (Fin.castLE hp j) = 0 ∨ x (Fin.castLE hp j) = 1}

/-- Membership in `binary_prefix_points_on_subset hp P J` means belonging to `P` and having
binary coordinates on the prefix index set `J`. -/
theorem mem_binary_prefix_points_on_subset_iff
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ))
    (J : Finset (Fin p))
    (x : Fin n → ℝ) :
    x ∈ binary_prefix_points_on_subset hp P J ↔
      x ∈ P ∧ ∀ j ∈ J, x (Fin.castLE hp j) = 0 ∨ x (Fin.castLE hp j) = 1 :=
  Iff.rfl

/-- Selecting all prefix indices gives the set `zero_one_points hp P` of points of `P`
with binary first `p` coordinates. -/
theorem binary_prefix_points_on_subset_univ_eq_zero_one_points
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    binary_prefix_points_on_subset hp P (Finset.univ : Finset (Fin p)) = zero_one_points hp P := by
  ext x
  simp [mem_binary_prefix_points_on_subset_iff, mem_zero_one_points_iff, Finset.mem_univ]

/-- Selecting all prefix indices gives `prefix_binary_points` at stage `p`. -/
theorem binary_prefix_points_on_subset_univ_eq_prefix_binary_points
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    binary_prefix_points_on_subset hp P (Finset.univ : Finset (Fin p)) =
      prefix_binary_points hp P (Nat.le_refl p) :=
  (binary_prefix_points_on_subset_univ_eq_zero_one_points hp P).trans
    (prefix_binary_points_full_eq_zero_one_points hp P).symm

/-- The affine change of variables `χ_i = (1 + x_i) / 2` taking `±1` coordinates to binary
coordinates. -/
@[expose] noncomputable def signToBinary {V : Type u} (x : V → ℝ) : V → ℝ :=
  fun i ↦ (1 + x i) / 2

/-- The affine rescaling evaluates to `(1 + x i) / 2` at coordinate `i`. -/
@[simp] theorem signToBinary_apply {V : Type u} (x : V → ℝ) (i : V) :
    signToBinary x i = (1 + x i) / 2 :=
  rfl

/-- If each coordinate of `x` is `-1` or `1`, each rescaled coordinate is `0` or `1`. -/
theorem signToBinary_eq_zero_or_one
    {V : Type u} (x : V → ℝ) (hx : ∀ i, x i = -1 ∨ x i = 1) (i : V) :
    signToBinary x i = 0 ∨ signToBinary x i = 1 := by
  rcases hx i with hxi | hxi
  · left
    norm_num [signToBinary, hxi]
  · right
    norm_num [signToBinary, hxi]
