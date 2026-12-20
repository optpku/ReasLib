/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting inequalities in the last binary coordinate

An inequality valid on the last-coordinate-zero slice of a binary set
extends to the whole set by assigning a coefficient to the last
coordinate. When the last-coordinate-one slice is nonempty, the largest
valid coefficient is the right-hand side minus the maximum of the
partial left-hand side on that slice.

The module also treats lifting from the last-coordinate-one slice and
bounds the dimension of the lifted equality face using the equality
face on the zero slice.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Sections 7.2 and 7.7.
-/

open scoped BigOperators Matrix

@[expose] public section

section LastCoordinateLifting

variable {n : ℕ}

/-- The slice cut out by fixing the last coordinate to `r`. -/
def last_coordinate_eq_set (n : ℕ) (r : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x (Fin.last n) = r}

/-- Membership in `last_coordinate_eq_set n r` means that the last coordinate equals `r`. -/
theorem mem_last_coordinate_eq_set_iff {r : ℝ} {x : Fin (n + 1) → ℝ} :
    x ∈ last_coordinate_eq_set n r ↔ x (Fin.last n) = r :=
  Iff.rfl

/-- The partial left-hand side `∑_{i < n} αᵢ xᵢ` obtained by omitting the last coordinate. -/
def partial_lifting_value (α : Fin n → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, α i * x i.castSucc

/-- Expanding `partial_lifting_value α x` recovers the sum over the non-last coordinates. -/
theorem partial_lifting_value_eq_sum
    (α : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    partial_lifting_value α x = ∑ i : Fin n, α i * x i.castSucc :=
  rfl

/-- The objective values `∑_{i < n} αᵢ xᵢ` attained on the slice `S ∩ {x_last = r}`. -/
def last_coordinate_slice_values
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (r : ℝ) : Set ℝ :=
  partial_lifting_value α '' (S ∩ last_coordinate_eq_set n r)

/-- Membership in `last_coordinate_slice_values S α r` means that the value is attained by some
point of `S` with last coordinate `r`. -/
theorem mem_last_coordinate_slice_values_iff
    {S : Set (Fin (n + 1) → ℝ)}
    {α : Fin n → ℝ}
    {r t : ℝ} :
    t ∈ last_coordinate_slice_values S α r ↔
      ∃ x : Fin (n + 1) → ℝ, x ∈ S ∧ x (Fin.last n) = r ∧ partial_lifting_value α x = t := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, mem_last_coordinate_eq_set_iff.mp hx.2, rfl⟩
  · rintro ⟨x, hxS, hxlast, rfl⟩
    exact ⟨x, ⟨hxS, mem_last_coordinate_eq_set_iff.mpr hxlast⟩, rfl⟩

/-- The canonical lifted coefficient vector `Fin.snoc α αn` evaluates against `x` as the
expression `∑_{i < n} αᵢ xᵢ + αn x_last`. -/
theorem dotProduct_last_coordinate_lifting_coeffs
    (α : Fin n → ℝ)
    (αn : ℝ)
    (x : Fin (n + 1) → ℝ) :
    Fin.snoc α αn ⬝ᵥ x =
      partial_lifting_value α x + αn * x (Fin.last n) := by
  simp [partial_lifting_value, dotProduct, Fin.sum_univ_castSucc, add_comm]

/-- The coefficient obtained from the supremum of objective values on the `x_last = 1` slice. -/
noncomputable def last_coordinate_lifting_coefficient
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ) : ℝ :=
  β - sSup (last_coordinate_slice_values S α 1)

/-- Expanding `last_coordinate_lifting_coefficient S α β` recovers the formula
`β - sup {∑_{i < n} αᵢ xᵢ | x ∈ S, x_last = 1}`. -/
theorem last_coordinate_lifting_coefficient_eq
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ) :
    last_coordinate_lifting_coefficient S α β =
      β - sSup (last_coordinate_slice_values S α 1) :=
  rfl

/-- The last-coordinate coefficients that keep the lifted inequality valid on `S`. -/
def valid_last_coordinate_lifting_coefficients
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ) : Set ℝ :=
  {αn | is_valid_inequality S (Fin.snoc α αn) β}

/-- Membership in `valid_last_coordinate_lifting_coefficients S α β` is exactly validity of the
corresponding lifted inequality. -/
theorem mem_valid_last_coordinate_lifting_coefficients_iff
    {S : Set (Fin (n + 1) → ℝ)}
    {α : Fin n → ℝ}
    {β αn : ℝ} :
    αn ∈ valid_last_coordinate_lifting_coefficients S α β ↔
      is_valid_inequality S (Fin.snoc α αn) β :=
  Iff.rfl

/-- The set of binary vectors in `ℝ^(n + 1)` is finite. -/
private lemma zeroOnePointsUniv_finite :
    Set.Finite
      (zero_one_points
        (Nat.le_refl (n + 1))
        (Set.univ : Set (Fin (n + 1) → ℝ))) := by
  let binaryBox : Set (Fin (n + 1) → ℝ) :=
    {x | ∀ i : Fin (n + 1), x i ∈ ({(0 : ℝ), 1} : Set ℝ)}
  have hbinaryBoxFinite : binaryBox.Finite := by
    -- Enumerate the two coordinate choices independently.
    simpa [binaryBox, Set.pi] using
      (Set.Finite.pi' (t := fun _ : Fin (n + 1) ↦ ({(0 : ℝ), 1} : Set ℝ))
        fun _ ↦ by simp)
  -- Rephrase `zero_one_points` as the coordinatewise `{0, 1}` box.
  refine hbinaryBoxFinite.subset ?_
  intro x hx
  rw [mem_zero_one_points_univ_iff] at hx
  intro i
  specialize hx i
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

/-- The partial objective attains its maximum on the nonempty
`x_last = 1` slice of a binary set. -/
private lemma lastCoordinateSliceValues_isGreatest
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1)) :
    IsGreatest
      (last_coordinate_slice_values S α 1)
      (sSup (last_coordinate_slice_values S α 1)) := by
  have hSfinite : S.Finite := zeroOnePointsUniv_finite.subset hS_binary
  have honeSliceFinite : (S ∩ last_coordinate_eq_set n 1).Finite := by
    -- The relevant slice is a subset of the finite binary set `S`.
    refine hSfinite.subset ?_
    intro x hx
    exact hx.1
  have hvaluesFinite : (last_coordinate_slice_values S α 1).Finite := by
    -- The slice-value set is the image of the finite slice under the partial objective.
    simpa [last_coordinate_slice_values] using honeSliceFinite.image (partial_lifting_value α)
  have hvaluesNonempty : (last_coordinate_slice_values S α 1).Nonempty := by
    rcases hone_slice_nonempty with ⟨x, hx⟩
    refine ⟨partial_lifting_value α x, ?_⟩
    exact mem_last_coordinate_slice_values_iff.mpr
      ⟨x, hx.1, mem_last_coordinate_eq_set_iff.mp hx.2, rfl⟩
  -- Finite nonempty subsets of `ℝ` contain their supremum.
  refine ⟨hvaluesNonempty.csSup_mem hvaluesFinite, ?_⟩
  intro t ht
  exact le_csSup hvaluesFinite.bddAbove ht

/-- If a binary set has a nonempty `x_last = 1` slice, a maximizer of the partial objective
on that slice attains equality in the lifted inequality. -/
private lemma existsTightPointOnOneSlice
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1)) :
    ∃ x : Fin (n + 1) → ℝ,
      x ∈ S ∧
        x (Fin.last n) = 1 ∧
          Fin.snoc α (last_coordinate_lifting_coefficient S α β) ⬝ᵥ x = β := by
  have hGreatest := lastCoordinateSliceValues_isGreatest S α hS_binary hone_slice_nonempty
  rcases mem_last_coordinate_slice_values_iff.mp hGreatest.1 with ⟨x, hxS, hxlast, hxvalue⟩
  refine ⟨x, hxS, hxlast, ?_⟩
  -- Substituting the maximizing slice value into the lifting formula makes the inequality tight.
  calc
    Fin.snoc α (last_coordinate_lifting_coefficient S α β) ⬝ᵥ x
        = partial_lifting_value α x +
            last_coordinate_lifting_coefficient S α β * x (Fin.last n) := by
            rw [dotProduct_last_coordinate_lifting_coeffs]
    _ = sSup (last_coordinate_slice_values S α 1) +
          (β - sSup (last_coordinate_slice_values S α 1)) * 1 := by
          rw [hxvalue, last_coordinate_lifting_coefficient_eq, hxlast]
    _ = β := by ring

/-- Affine combinations of points with last coordinate `0` still have
last coordinate `0`. -/
private lemma affineSpan_subset_lastCoordinateEqZero
    (T : Set (Fin (n + 1) → ℝ))
    (hT : T ⊆ last_coordinate_eq_set n 0) :
    (affineSpan ℝ T : Set (Fin (n + 1) → ℝ)) ⊆ last_coordinate_eq_set n 0 := by
  have hhyperplane :
      T ⊆ {x : Fin (n + 1) → ℝ | Pi.single (Fin.last n) (1 : ℝ) ⬝ᵥ x = 0} := by
    intro x hxT
    have hxlast : x (Fin.last n) = 0 := mem_last_coordinate_eq_set_iff.mp (hT hxT)
    simp [dotProduct, Pi.single_apply, hxlast]
  have hAff :=
    affineSpan_subset_hyperplane_of_subset
      (S := T)
      (c := Pi.single (Fin.last n) (1 : ℝ))
      (δ := 0)
      hhyperplane
  intro x hx
  rw [mem_last_coordinate_eq_set_iff]
  simpa [dotProduct, Pi.single_apply] using hAff hx

/-- Let `S ⊆ {0,1}^(n+1)` and assume the inequality
`∑_{i < n} αᵢ xᵢ ≤ β` is valid on the slice `S ∩ {x_last = 0}` and that the slice
`S ∩ {x_last = 1}` is nonempty. Then the coefficient
`β - max {∑_{i < n} αᵢ xᵢ | x ∈ S, x_last = 1}` is the greatest last-coordinate coefficient for
which the lifted inequality is valid on `S`. -/
theorem binary_last_coordinate_lifting_maximal
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hvalid_zero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 0)
        (Fin.snoc α 0)
        β)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1)) :
    IsGreatest
      (valid_last_coordinate_lifting_coefficients S α β)
      (last_coordinate_lifting_coefficient S α β) := by
  have hGreatest :=
    lastCoordinateSliceValues_isGreatest S α hS_binary hone_slice_nonempty
  refine ⟨?_, ?_⟩
  · -- First show that the canonical coefficient yields a valid lifted inequality on all of `S`.
    rw [mem_valid_last_coordinate_lifting_coefficients_iff]
    apply is_valid_inequality_iff.mpr
    intro x hxS
    have hxlast_binary :
        x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 :=
      (mem_zero_one_points_univ_iff.mp (hS_binary hxS)) (Fin.last n)
    rcases hxlast_binary with hxlast0 | hxlast1
    · have hzero_valid :
          Fin.snoc α 0 ⬝ᵥ x ≤ β := by
        exact is_valid_inequality_iff.mp hvalid_zero ⟨hxS, mem_last_coordinate_eq_set_iff.mpr hxlast0⟩
      -- On the zero slice, the new last coefficient disappears.
      calc
        Fin.snoc α (last_coordinate_lifting_coefficient S α β) ⬝ᵥ x
            = Fin.snoc α 0 ⬝ᵥ x := by
                simp [dotProduct_last_coordinate_lifting_coeffs, hxlast0]
        _ ≤ β := hzero_valid
    · have hxslice :
          partial_lifting_value α x ∈ last_coordinate_slice_values S α 1 := by
        exact mem_last_coordinate_slice_values_iff.mpr ⟨x, hxS, hxlast1, rfl⟩
      have hpartial_le :
          partial_lifting_value α x ≤ sSup (last_coordinate_slice_values S α 1) :=
        hGreatest.2 hxslice
      -- On the one slice, the supremum bound is exactly the amount subtracted in the lift.
      have hbound :
          partial_lifting_value α x +
              (β - sSup (last_coordinate_slice_values S α 1)) ≤
            β := by
        linarith
      simpa [dotProduct_last_coordinate_lifting_coeffs, last_coordinate_lifting_coefficient_eq,
        hxlast1] using hbound
  · intro αn hαn
    have hvalidαn :
        is_valid_inequality S (Fin.snoc α αn) β :=
      (mem_valid_last_coordinate_lifting_coefficients_iff.mp hαn)
    rcases existsTightPointOnOneSlice S α β hS_binary hone_slice_nonempty with
      ⟨x, hxS, hxlast, hxtight⟩
    have hαn_bound :
        partial_lifting_value α x + αn ≤ β := by
      simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast] using is_valid_inequality_iff.mp hvalidαn hxS
    have hcoeff_eq :
        partial_lifting_value α x + last_coordinate_lifting_coefficient S α β = β := by
      simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast] using hxtight
    -- Evaluating any valid lift at a tight slice maximizer bounds its last coefficient.
    linarith

/-- For a binary set `S` with a nonempty last-coordinate-one slice, a valid inequality on the
last-coordinate-zero slice extends to a valid lifted inequality on all of `S` using
`last_coordinate_lifting_coefficient S α β`. -/
theorem binary_last_coordinate_lifting_is_valid
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hvalid_zero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 0)
        (Fin.snoc α 0)
        β)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1)) :
    is_valid_inequality
      S
      (Fin.snoc α (last_coordinate_lifting_coefficient S α β))
      β := by
  -- Validity is the membership half of the maximality statement.
  simpa [mem_valid_last_coordinate_lifting_coefficients_iff] using
    (binary_last_coordinate_lifting_maximal S α β hS_binary hvalid_zero hone_slice_nonempty).1

/-- Let `S ⊆ {0,1}^(n+1)` and suppose `∑_{i < n} αᵢ xᵢ ≤ β` is valid on the
last-coordinate-one slice of `S`. If the partial sum attains its supremum `M` on the
last-coordinate-zero slice, then `∑_{i < n} αᵢ xᵢ + (M − β) x_last ≤ β + (M − β)` is
valid on the convex hull of `S`. Attainment supplies nonemptiness of the zero slice. -/
theorem binary_last_coordinate_lifting_from_one_slice_valid
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) (Set.univ : Set (Fin (n + 1) → ℝ)))
    (hvalid_one :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 1)
        (Fin.snoc α 0)
        β)
    (hmax :
      IsGreatest
        (last_coordinate_slice_values S α 0)
        (sSup (last_coordinate_slice_values S α 0))) :
    is_valid_inequality
      (convexHull ℝ S)
      (Fin.snoc α
        (sSup (last_coordinate_slice_values S α 0) - β))
      (β + (sSup (last_coordinate_slice_values S α 0) - β)) := by
  -- Reduce validity on the convex hull to validity on the original binary set `S`.
  refine is_valid_inequality_convexHull_iff.mpr (is_valid_inequality_iff.mpr ?_)
  intro x hxS
  have hxlast_binary :
      x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 :=
    (mem_zero_one_points_univ_iff.mp (hS_binary hxS)) (Fin.last n)
  rcases hxlast_binary with hxlast0 | hxlast1
  · -- On the `x_last = 0` slice, bound the partial objective by the attained slice supremum.
    have hxslice :
        partial_lifting_value α x ∈ last_coordinate_slice_values S α 0 := by
      exact mem_last_coordinate_slice_values_iff.mpr ⟨x, hxS, hxlast0, rfl⟩
    have hpartial_le :
        partial_lifting_value α x ≤ sSup (last_coordinate_slice_values S α 0) :=
      hmax.2 hxslice
    have hbound :
        partial_lifting_value α x ≤
          β + (sSup (last_coordinate_slice_values S α 0) - β) := by
      linarith
    simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast0] using hbound
  · -- On the `x_last = 1` slice, reuse the given valid inequality before adding the lift.
    have hpartial_le :
        partial_lifting_value α x ≤ β := by
      simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast1] using
        is_valid_inequality_iff.mp hvalid_one ⟨hxS, mem_last_coordinate_eq_set_iff.mpr hxlast1⟩
    have hbound :
        partial_lifting_value α x + (sSup (last_coordinate_slice_values S α 0) - β) ≤
          β + (sSup (last_coordinate_slice_values S α 0) - β) := by
      linarith
    simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast1] using hbound

/-- For a binary set `S` with a nonempty last-coordinate-one slice and a valid inequality on
the last-coordinate-zero slice, every coefficient that gives a valid lift on `S` is bounded
above by `last_coordinate_lifting_coefficient S α β`. -/
theorem binary_last_coordinate_lifting_upper_bound
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hvalid_zero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 0)
        (Fin.snoc α 0)
        β)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1))
    {αn : ℝ}
    (hvalid : is_valid_inequality S (Fin.snoc α αn) β) :
    αn ≤ last_coordinate_lifting_coefficient S α β := by
  -- The order part of maximality bounds every other valid last-coordinate coefficient.
  exact
    (binary_last_coordinate_lifting_maximal S α β hS_binary hvalid_zero hone_slice_nonempty).2
      ((mem_valid_last_coordinate_lifting_coefficients_iff).2 hvalid)

/-- Let `S` be binary, with a valid inequality `∑_{i < n} αᵢ xᵢ ≤ β` on its last-coordinate-zero
slice and a nonempty last-coordinate-one slice. If the equality section of
`conv(S) ∩ {x_last = 0}` has dimension `d` and is nonempty, then the lifted equality section
is an exposed face of `conv(S)` of dimension at least `d + 1`. -/
theorem binary_last_coordinate_lifting_face_dimension_lower_bound
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (d : ℕ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hvalid_zero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 0)
        (Fin.snoc α 0)
        β)
    (hone_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 1))
    (hzero_slice_face_nonempty :
      Set.Nonempty
        (face_set
          (convexHull ℝ S ∩ last_coordinate_eq_set n 0)
          (Fin.snoc α 0)
          β))
    (hzero_slice_face_dim :
      Module.finrank ℝ
          (affineSpan ℝ
            (face_set
              (convexHull ℝ S ∩ last_coordinate_eq_set n 0)
              (Fin.snoc α 0)
              β)).direction =
        d) :
    IsExposed ℝ
      (convexHull ℝ S)
      (face_set
        (convexHull ℝ S)
        (Fin.snoc α (last_coordinate_lifting_coefficient S α β))
        β) ∧
      d + 1 ≤
        Module.finrank ℝ
          (affineSpan ℝ
            (face_set
              (convexHull ℝ S)
              (Fin.snoc α (last_coordinate_lifting_coefficient S α β))
              β)).direction := by
  let coeff := last_coordinate_lifting_coefficient S α β
  let F0 : Set (Fin (n + 1) → ℝ) :=
    face_set
      (convexHull ℝ S ∩ last_coordinate_eq_set n 0)
      (Fin.snoc α 0)
      β
  let F : Set (Fin (n + 1) → ℝ) :=
    face_set
      (convexHull ℝ S)
      (Fin.snoc α coeff)
      β
  have hvalid :
      is_valid_inequality S (Fin.snoc α coeff) β :=
    binary_last_coordinate_lifting_is_valid S α β hS_binary hvalid_zero hone_slice_nonempty
  have hvalidHull :
      is_valid_inequality (convexHull ℝ S) (Fin.snoc α coeff) β :=
    (is_valid_inequality_convexHull_iff).2 hvalid
  have hF_exposed : IsExposed ℝ (convexHull ℝ S) F := by
    -- The lifted face is exposed because the lifted inequality is valid on the hull.
    simpa [F] using isExposed_face_set_of_valid_inequality hvalidHull
  have hF0_nonempty : F0.Nonempty := by
    simpa [F0] using hzero_slice_face_nonempty
  have hF0_dim :
      Module.finrank ℝ (affineSpan ℝ F0).direction = d := by
    simpa [F0] using hzero_slice_face_dim
  have hF0_subset_zero : F0 ⊆ last_coordinate_eq_set n 0 := by
    intro x hx
    exact (mem_face_set_iff.mp hx).1.2
  have hAffF0_subset_zero :
      (affineSpan ℝ F0 : Set (Fin (n + 1) → ℝ)) ⊆ last_coordinate_eq_set n 0 :=
    affineSpan_subset_lastCoordinateEqZero (T := F0) hF0_subset_zero
  have hF0_subset_F : F0 ⊆ F := by
    intro x hx
    rcases mem_face_set_iff.mp hx with ⟨hxbase, hxeq⟩
    rcases hxbase with ⟨hxHull, hxlast0Set⟩
    have hxlast0 : x (Fin.last n) = 0 := mem_last_coordinate_eq_set_iff.mp hxlast0Set
    refine (mem_face_set_iff).2 ⟨hxHull, ?_⟩
    -- Points on the zero slice satisfy the lifted equation exactly when they satisfy the old one.
    calc
      Fin.snoc α coeff ⬝ᵥ x = Fin.snoc α 0 ⬝ᵥ x := by
        simp [dotProduct_last_coordinate_lifting_coeffs, hxlast0]
      _ = β := hxeq
  rcases existsTightPointOnOneSlice S α β hS_binary hone_slice_nonempty with
    ⟨xbar, hxbarS, hxbarlast, hxbarEq⟩
  have hxbarF : xbar ∈ F := by
    -- The maximizing `x_last = 1` point lies on the lifted face of `conv(S)`.
    refine (mem_face_set_iff).2 ⟨subset_convexHull ℝ S hxbarS, ?_⟩
    simpa [coeff] using hxbarEq
  have hxbar_not_mem_affF0 : xbar ∉ affineSpan ℝ F0 := by
    intro hxbarAff
    have hxbarlast0 : xbar (Fin.last n) = 0 := by
      exact mem_last_coordinate_eq_set_iff.mp (hAffF0_subset_zero hxbarAff)
    linarith
  have hAff_lt : affineSpan ℝ F0 < affineSpan ℝ F := by
    -- The zero-slice face spans a proper affine subspace because `xbar` lies in `F` but not in
    -- the zero-slice hyperplane containing `affineSpan ℝ F0`.
    refine IsConcreteLE.lt_iff_le_and_exists.mpr ?_
    refine ⟨affineSpan_mono ℝ hF0_subset_F, xbar, ?_, hxbar_not_mem_affF0⟩
    exact subset_affineSpan ℝ F hxbarF
  have hAffF0_nonempty :
      ((affineSpan ℝ F0 : AffineSubspace ℝ (Fin (n + 1) → ℝ)) :
        Set (Fin (n + 1) → ℝ)).Nonempty := by
    rcases hF0_nonempty with ⟨x, hx⟩
    exact ⟨x, subset_affineSpan ℝ F0 hx⟩
  have hDir_lt :
      (affineSpan ℝ F0).direction < (affineSpan ℝ F).direction :=
    AffineSubspace.direction_lt_of_nonempty
      (k := ℝ)
      (V := Fin (n + 1) → ℝ)
      (P := Fin (n + 1) → ℝ)
      (s₁ := affineSpan ℝ F0)
      (s₂ := affineSpan ℝ F)
      hAff_lt
      hAffF0_nonempty
  have hFinrank_lt :
      Module.finrank ℝ (affineSpan ℝ F0).direction <
        Module.finrank ℝ (affineSpan ℝ F).direction :=
    Submodule.finrank_lt_finrank_of_lt (K := ℝ) (V := Fin (n + 1) → ℝ) hDir_lt
  have hdim_lower :
      d + 1 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
    have hdlt : d < Module.finrank ℝ (affineSpan ℝ F).direction := by
      rw [← hF0_dim]
      exact hFinrank_lt
    exact Nat.succ_le_of_lt hdlt
  exact ⟨by simpa [F, coeff] using hF_exposed, by simpa [F, coeff] using hdim_lower⟩

end LastCoordinateLifting

end
