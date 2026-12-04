/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Logic.Function.Iterate
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.LinearProgramming

import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Split hulls and split closures

An integral split divides the feasible points into the two halfspaces
`π · x ≤ π₀` and `π · x ≥ π₀ + 1`. The split hull is the convex hull of
their union within the feasible set, and the split closure intersects the
split hulls. Primitive normals suffice for the pure-integer closure.

For mixed-integer systems, split normals are supported on the designated
integer coordinates. The module relates the split hull and split-inequality
descriptions and shows that the split closure lies between the convex
hull of the mixed-integer feasible points and the original polyhedron.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 5.
-/

open scoped BigOperators Matrix

public section

variable {m n : ℕ}

/-- For `P = {x : ℝ^n | A x ≤ b}` and an index set `I` of integer
variables, the mixed-integer feasible set consists of the points of `P` whose `I`-coordinates are
integral. -/
@[expose] def mixed_integer_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  primal_feasible_region A b ∩
    {x : Fin n → ℝ | ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)}

/-- Membership in `mixed_integer_feasible_set A b I` is the conjunction of the polyhedral
constraints `A x ≤ b` and the integrality of the coordinates indexed by `I`. -/
theorem mem_mixed_integer_feasible_set_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ mixed_integer_feasible_set A b I ↔
      A *ᵥ x ≤ b ∧ ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ) :=
  Iff.rfl

/-- A point belongs to the mixed-integer feasible set intersected with the nonnegative orthant
exactly when it satisfies `A *ᵥ x ≤ b`, is nonnegative, and is integral on the coordinates in
`I`. -/
theorem mem_mixed_integer_feasible_set_inter_nonnegative_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ mixed_integer_feasible_set A b I ∩ {x : Fin n → ℝ | 0 ≤ x} ↔
      A *ᵥ x ≤ b ∧ 0 ≤ x ∧ ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ) := by
  rw [Set.mem_inter_iff, mem_mixed_integer_feasible_set_iff]
  constructor
  · rintro ⟨hx, hx_nonneg⟩
    exact ⟨hx.1, hx_nonneg, hx.2⟩
  · rintro ⟨hAx, hx_nonneg, hI⟩
    exact ⟨⟨hAx, hI⟩, hx_nonneg⟩

/-- The scalar product `π x` of an integer vector `π` with a real vector `x`, viewed in `ℝ`. -/
@[expose] def split_dot (π : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  (fun j ↦ (π j : ℝ)) ⬝ᵥ x

/-- `split_dot π x` is the finite sum `∑ j, π_j x_j` over the coordinates. -/
theorem split_dot_eq_sum
    (π : Fin n → ℤ)
    (x : Fin n → ℝ) :
    split_dot π x = ∑ j : Fin n, (π j : ℝ) * x j := by
  -- Unfold the dot product once to expose the coordinate sum formula.
  simp [split_dot, dotProduct]

/-- The open strip `π₀ < π x < π₀ + 1` associated with integral split data `(π, π₀)`. -/
@[expose] def split_strip
    (π : Fin n → ℤ)
    (π0 : ℤ) : Set (Fin n → ℝ) :=
  split_dot π ⁻¹' Set.Ioo (π0 : ℝ) ((π0 : ℝ) + 1)

/-- Membership in `split_strip π π0` is exactly the strict double inequality
`π₀ < π x < π₀ + 1`. -/
theorem mem_split_strip_iff
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ} :
    x ∈ split_strip π π0 ↔
      (π0 : ℝ) < split_dot π x ∧ split_dot π x < (π0 : ℝ) + 1 :=
  Iff.rfl

/-- The lower branch `{x ∈ P | π x ≤ π₀}` of the split disjunction attached to `(π, π₀)`. -/
@[expose] def split_branch_lower
    (P : Set (Fin n → ℝ))
    (π : Fin n → ℤ)
    (π0 : ℤ) : Set (Fin n → ℝ) :=
  P ∩ {x : Fin n → ℝ | split_dot π x ≤ (π0 : ℝ)}

/-- Membership in `split_branch_lower P π π0` means belonging to `P` and satisfying `π x ≤ π₀`. -/
theorem mem_split_branch_lower_iff
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ} :
    x ∈ split_branch_lower P π π0 ↔ x ∈ P ∧ split_dot π x ≤ (π0 : ℝ) :=
  Iff.rfl

/-- The upper branch `{x ∈ P | π₀ + 1 ≤ π x}` of the split disjunction attached to `(π, π₀)`. -/
@[expose] def split_branch_upper
    (P : Set (Fin n → ℝ))
    (π : Fin n → ℤ)
    (π0 : ℤ) : Set (Fin n → ℝ) :=
  P ∩ {x : Fin n → ℝ | (π0 : ℝ) + 1 ≤ split_dot π x}

/-- Membership in `split_branch_upper P π π0` means belonging to `P` and satisfying
`π₀ + 1 ≤ π x`. -/
theorem mem_split_branch_upper_iff
    {P : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ} :
    x ∈ split_branch_upper P π π0 ↔ x ∈ P ∧ (π0 : ℝ) + 1 ≤ split_dot π x :=
  Iff.rfl

/-- The split hull `P^(π, π₀)` is the convex hull of the lower and upper split branches. -/
@[expose] def split_hull
    (P : Set (Fin n → ℝ))
    (π : Fin n → ℤ)
    (π0 : ℤ) : Set (Fin n → ℝ) :=
  convexHull ℝ (split_branch_lower P π π0 ∪ split_branch_upper P π π0)

/-- The pure-integer split closure `P^split` is the intersection of all split hulls cut
out by nonzero integral split vectors when every coordinate is indexed as integral. -/
@[expose] def split_closure (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋂ π : {π : Fin n → ℤ // π ≠ 0}, ⋂ π0 : ℤ, split_hull P π.1 π0

namespace SplitHullNotation

scoped notation:max P "^(" π ", " π0 ")" => split_hull P π π0
scoped notation:max P "^split" => split_closure P

end SplitHullNotation

open scoped SplitHullNotation

/-- For a fixed integer normal and threshold, split hulls are monotone in the ambient set. -/
theorem split_hull_mono
    {P Q : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    (hPQ : P ⊆ Q) :
    P^(π, π0) ⊆ Q^(π, π0) := by
  -- Lift branch membership through `hPQ`, then apply `convexHull_mono`.
  rw [split_hull, split_hull]
  refine convexHull_mono ?_
  intro x hx
  rcases hx with hx | hx
  · left
    exact (mem_split_branch_lower_iff).2
      ⟨hPQ (mem_split_branch_lower_iff.mp hx).1, (mem_split_branch_lower_iff.mp hx).2⟩
  · right
    exact (mem_split_branch_upper_iff).2
      ⟨hPQ (mem_split_branch_upper_iff.mp hx).1, (mem_split_branch_upper_iff.mp hx).2⟩

/-- The split hull of a convex set is contained in that set for every integer normal and threshold. -/
theorem split_hull_subset_of_convex
    (P : Set (Fin n → ℝ))
    (hP : Convex ℝ P)
    (π : Fin n → ℤ)
    (π0 : ℤ) :
    P^(π, π0) ⊆ P := by
  rw [split_hull]
  refine convexHull_min ?_ hP
  intro x hx
  rcases hx with hx | hx
  · exact (mem_split_branch_lower_iff.mp hx).1
  · exact (mem_split_branch_upper_iff.mp hx).1

/-- In the pure-integer case, membership in `P^split` means belonging to every split hull
`P^(π, π₀)` cut out by nonzero integral split data. -/
@[simp] theorem mem_split_closure_iff
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ P^split ↔ ∀ π : {π : Fin n → ℤ // π ≠ 0}, ∀ π0 : ℤ, x ∈ P^(π, π0) := by
  simp [split_closure]

/-- The mixed-integer split closure relative to `I` is the intersection of `P` with all
split hulls whose nonzero integral normals vanish on the coordinates outside `I`. -/
@[expose] def mixed_integer_split_closure (P : Set (Fin n → ℝ)) (I : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  P ∩ ⋂ π : {π : Fin n → ℤ // π ≠ 0 ∧ ∀ j ∈ Iᶜ, π j = 0},
    ⋂ π0 : ℤ, split_hull P π.1 π0

/-- Membership in the mixed-integer split closure requires membership in the ambient set and in
each split hull for a supported nonzero normal and any integer threshold. -/
theorem mem_mixed_integer_split_closure_iff
    (P : Set (Fin n → ℝ)) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ mixed_integer_split_closure P I ↔ x ∈ P ∧
      ∀ π : {π : Fin n → ℤ // π ≠ 0 ∧ ∀ j ∈ Iᶜ, π j = 0},
        ∀ π0 : ℤ, x ∈ split_hull P π.1 π0 := by
  simp [mixed_integer_split_closure]

/-- A split for the mixed-integer index set `I` is a pair `(π, π₀) ∈ ℤ^n × ℤ` whose coefficient
vector vanishes on the continuous-variable indices and whose coefficient vector is nonzero. -/
structure Split (I : Finset (Fin n)) where
  π : Fin n → ℤ
  π0 : ℤ
  nonzero : π ≠ 0
  zero_on_continuous : ∀ j ∈ Iᶜ, π j = 0

/-- The dot product with an integer normal commutes with affine interpolation. -/
lemma split_dot_lineMap
    (π : Fin n → ℤ)
    (x y : Fin n → ℝ)
    (t : ℝ) :
    split_dot π ((1 - t) • x + t • y) =
      (1 - t) * split_dot π x + t * split_dot π y := by
  -- Expand the split functional coordinatewise and distribute across the affine combination.
  rw [split_dot_eq_sum, split_dot_eq_sum, split_dot_eq_sum]
  calc
    ∑ j : Fin n, (π j : ℝ) * (((1 - t) • x + t • y) j)
        = ∑ j : Fin n, ((1 - t) * ((π j : ℝ) * x j) + t * ((π j : ℝ) * y j)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Pi.add_apply, Pi.smul_apply]
            ring
    _ = (1 - t) * ∑ j : Fin n, (π j : ℝ) * x j +
          t * ∑ j : Fin n, (π j : ℝ) * y j := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (1 - t) * split_dot π x + t * split_dot π y := by
          rw [split_dot_eq_sum, split_dot_eq_sum]

namespace Split

/-- Form a split from a nonzero integer normal supported on `I` and an integer threshold. -/
@[expose]
def ofSupportedNormal {I : Finset (Fin n)} (π : {v : Fin n → ℤ // v ≠ 0 ∧ ∀ j ∈ Iᶜ, v j = 0}) (π0 : ℤ) : Split I :=
  ⟨π.1, π0, π.2.1, π.2.2⟩

/-- A pure split uses every coordinate as an integer coordinate, so its normal
vacuously vanishes on the complement of the integer index set. -/
private theorem zeroOnContinuousUniv
    (π : {π : Fin n → ℤ // π ≠ 0})
    (_π0 : ℤ) :
    ∀ j ∈ (Finset.univ : Finset (Fin n))ᶜ, π.1 j = 0 := by
  -- The complement of `Finset.univ` is empty, so there are no coordinates to check.
  intro j hj
  simp at hj

/-- Form a pure split from a nonzero integer normal and an integer threshold,
taking every coordinate as integral. -/
@[expose] def ofPureNormal
    (π : {π : Fin n → ℤ // π ≠ 0})
    (π0 : ℤ) :
    Split (Finset.univ : Finset (Fin n)) :=
  ofSupportedNormal ⟨π.1, π.2, by exact zeroOnContinuousUniv π π0⟩ π0

/-- The function interpretation of a supported split evaluates its integer coefficient vector. -/
@[expose] def coefficientCoeFun (I : Finset (Fin n)) : CoeFun (Split I) (fun _ ↦ Fin n → ℤ) where
  coe s := s.π

/-- The coefficient vector of a split vanishes on the coordinates outside the integer index set
`I`. -/
theorem coeff_eq_zero_of_not_mem
    {I : Finset (Fin n)}
    (s : Split I)
    {j : Fin n}
    (hj : j ∉ I) :
    s.π j = 0 :=
  s.zero_on_continuous j (by simpa using hj)

/-- The scalar product with the normal of a supported split is affine along a line. -/
theorem dot_lineMap {I : Finset (Fin n)}
    (s : Split I)
    (x y : Fin n → ℝ)
    (t : ℝ) :
    split_dot s.π (AffineMap.lineMap x y t) =
      (1 - t) * split_dot s.π x + t * split_dot s.π y := by
  simpa only [AffineMap.lineMap_apply_module] using split_dot_lineMap s.π x y t

end Split

/-- The scalar product of a supported split is the sum over the integer-variable
indices `I`. -/
lemma splitDot_eq_sum_filterIntegerIndices
    (I : Finset (Fin n))
    (s : Split I)
    (x : Fin n → ℝ) :
    split_dot s.π x = I.sum (fun j ↦ (s.π j : ℝ) * x j) := by
  -- Rewrite the dot product as the full finite sum, then show the complementary coordinates
  -- vanish because a split has zero coefficients on continuous variables.
  rw [split_dot_eq_sum]
  calc
    ∑ j : Fin n, (s.π j : ℝ) * x j
        = I.sum (fun j ↦ (s.π j : ℝ) * x j) + Iᶜ.sum (fun j ↦ (s.π j : ℝ) * x j) := by
            simpa using
              (Finset.sum_add_sum_compl (s := I) (f := fun j : Fin n ↦ (s.π j : ℝ) * x j)).symm
    _ = I.sum (fun j ↦ (s.π j : ℝ) * x j) := by
          have hcompl :
              Iᶜ.sum (fun j ↦ (s.π j : ℝ) * x j) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j hj
            simp [s.coeff_eq_zero_of_not_mem, show j ∉ I by simpa using hj]
          rw [hcompl, add_zero]

/-- If `x` is integral on the coordinates indexed by `I`, then the split scalar product `π x` is
an integer for every split over `I`. -/
theorem split_dot_integral_of_integral_coordinates
    (I : Finset (Fin n))
    (s : Split I)
    {x : Fin n → ℝ}
    (hx : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) :
    ∃ z : ℤ, split_dot s.π x = (z : ℝ) := by
  classical
  -- Sum the chosen witnesses over `I.attach` so each summand carries its membership proof.
  let zI : {j // j ∈ I} → ℤ := fun j ↦ Classical.choose (hx j.1 j.2)
  have hzI : ∀ j : {j // j ∈ I}, x j.1 = (zI j : ℝ) := by
    intro j
    exact Classical.choose_spec (hx j.1 j.2)
  refine ⟨I.attach.sum (fun j ↦ s.π j.1 * zI j), ?_⟩
  rw [splitDot_eq_sum_filterIntegerIndices]
  calc
    I.sum (fun j ↦ (s.π j : ℝ) * x j)
        = I.attach.sum (fun j ↦ (s.π j.1 : ℝ) * x j.1) := by
            simpa using
              (Finset.sum_attach I (fun j : Fin n ↦ (s.π j : ℝ) * x j)).symm
    _ = I.attach.sum (fun j ↦ (((s.π j.1) * zI j : ℤ) : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hzI j]
      simp only [Int.cast_mul]
    _ = ((I.attach.sum (fun j ↦ s.π j.1 * zI j) : ℤ) : ℝ) := by
          simp

/-- Every point of the mixed-integer feasible set satisfies one side of the split disjunction. -/
theorem mixed_integer_feasible_set_subset_split_union
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (s : Split I) :
    mixed_integer_feasible_set A b I ⊆
      split_branch_lower (primal_feasible_region A b) s.π s.π0 ∪
        split_branch_upper (primal_feasible_region A b) s.π s.π0 := by
  intro x hx
  -- Points of the mixed-integer set stay in the ambient polyhedron and have integral split value.
  rcases (mem_mixed_integer_feasible_set_iff A b I x).1 hx with ⟨hxP, hxInt⟩
  rcases split_dot_integral_of_integral_coordinates I s hxInt with ⟨z, hz⟩
  by_cases hle : z ≤ s.π0
  · left
    -- The integer split value lies on the lower side of the disjunction.
    refine (mem_split_branch_lower_iff).2 ⟨hxP, ?_⟩
    have hleR : (z : ℝ) ≤ (s.π0 : ℝ) := by
      exact_mod_cast hle
    simpa [hz] using hleR
  · right
    -- Otherwise the integer split value is at least `π₀ + 1`, so the upper branch applies.
    have hgt : s.π0 < z := lt_of_not_ge hle
    have hge : s.π0 + 1 ≤ z := Int.add_one_le_iff.mpr hgt
    refine (mem_split_branch_upper_iff).2 ⟨hxP, ?_⟩
    have hgeR : (s.π0 : ℝ) + 1 ≤ (z : ℝ) := by
      exact_mod_cast hge
    simpa [hz] using hgeR

/-- For a split `s = (π, π₀)`, the split polyhedron `P^(π, π₀)` is the convex hull of
`Π₁ ∪ Π₂`. -/
abbrev split_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {I : Finset (Fin n)}
    (s : Split I) : Set (Fin n → ℝ) :=
  (primal_feasible_region A b)^(s.π, s.π0)

/-- Membership in `split_polyhedron A b s` means membership in the split hull of the matrix
polyhedron `primal_feasible_region A b` cut out by `s`. -/
@[simp] theorem mem_split_polyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {I : Finset (Fin n)}
    {s : Split I}
    {x : Fin n → ℝ} :
    x ∈ split_polyhedron A b s ↔ x ∈ (primal_feasible_region A b)^(s.π, s.π0) :=
  Iff.rfl

section

variable {I : Finset (Fin n)}

/-- The intersection of a matrix feasible region with a split's lower half-space is convex. -/
lemma convex_split_polyhedron_lower_branch
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I) :
    Convex ℝ (split_branch_lower (primal_feasible_region A b) s.π s.π0) := by
  intro x hx y hy a c ha hc hac
  rcases (mem_split_branch_lower_iff.mp hx) with ⟨hxP, hxlower⟩
  rcases (mem_split_branch_lower_iff.mp hy) with ⟨hyP, hylower⟩
  have haeq : a = 1 - c := by
    linarith
  have hline :
      a • x + c • y = AffineMap.lineMap x y c := by
    ext i
    simp [AffineMap.lineMap_apply_module, haeq]
  refine (mem_split_branch_lower_iff).2 ⟨?_, ?_⟩
  · -- The ambient matrix polyhedron is convex.
    exact (convex_primal_feasible_region A b) hxP hyP ha hc hac
  · -- The split-dot lower inequality is preserved by convex combinations.
    rw [hline, Split.dot_lineMap]
    have hsplit :
        (1 - c) * split_dot s.π x + c * split_dot s.π y ≤
          (1 - c) * (s.π0 : ℝ) + c * (s.π0 : ℝ) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hxlower (sub_nonneg.mpr (by linarith)))
        (mul_le_mul_of_nonneg_left hylower hc)
    have hπ : (1 - c) * (s.π0 : ℝ) + c * (s.π0 : ℝ) = (s.π0 : ℝ) := by
      nlinarith
    exact hsplit.trans_eq hπ

/-- The intersection of a matrix feasible region with a split's upper half-space is convex. -/
lemma convex_split_polyhedron_upper_branch
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I) :
    Convex ℝ (split_branch_upper (primal_feasible_region A b) s.π s.π0) := by
  intro x hx y hy a c ha hc hac
  rcases (mem_split_branch_upper_iff.mp hx) with ⟨hxP, hxupper⟩
  rcases (mem_split_branch_upper_iff.mp hy) with ⟨hyP, hyupper⟩
  have haeq : a = 1 - c := by
    linarith
  have hline :
      a • x + c • y = AffineMap.lineMap x y c := by
    ext i
    simp [AffineMap.lineMap_apply_module, haeq]
  refine (mem_split_branch_upper_iff).2 ⟨?_, ?_⟩
  · -- The ambient matrix polyhedron is convex.
    exact (convex_primal_feasible_region A b) hxP hyP ha hc hac
  · -- The split-dot upper inequality is preserved by convex combinations.
    rw [hline, Split.dot_lineMap]
    have hsplit :
        (1 - c) * ((s.π0 : ℝ) + 1) + c * ((s.π0 : ℝ) + 1) ≤
          (1 - c) * split_dot s.π x + c * split_dot s.π y := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hxupper (sub_nonneg.mpr (by linarith)))
        (mul_le_mul_of_nonneg_left hyupper hc)
    have hπ : (1 - c) * ((s.π0 : ℝ) + 1) + c * ((s.π0 : ℝ) + 1) = (s.π0 : ℝ) + 1 := by
      nlinarith
    simpa [hπ] using hsplit

/-- A point of a split polyhedron in the open strip lies strictly between a lower-branch
point and an upper-branch point on a segment. -/
private theorem exists_branch_chord_of_mem_split_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I)
    (xbar : Fin n → ℝ)
    (hxbar_strip : xbar ∈ split_strip s.π s.π0)
    (hxbar : xbar ∈ split_polyhedron A b s) :
    ∃ xlower0 xupper0 : Fin n → ℝ,
      ∃ t : ℝ,
        xlower0 ∈ split_branch_lower (primal_feasible_region A b) s.π s.π0 ∧
        xupper0 ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 ∧
        t ∈ Set.Ioo (0 : ℝ) 1 ∧
        xbar = AffineMap.lineMap xlower0 xupper0 t := by
  let L := split_branch_lower (primal_feasible_region A b) s.π s.π0
  let U := split_branch_upper (primal_feasible_region A b) s.π s.π0
  have hL_convex : Convex ℝ L := by
    simpa [L] using convex_split_polyhedron_lower_branch A b s
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_split_polyhedron_upper_branch A b s
  have hxbar_not_lower : xbar ∉ L := by
    intro hx
    rcases (mem_split_strip_iff.mp hxbar_strip) with ⟨hgt, _⟩
    have hlower : split_dot s.π xbar ≤ (s.π0 : ℝ) := by
      simpa [L] using (mem_split_branch_lower_iff.mp hx).2
    linarith
  have hxbar_not_upper : xbar ∉ U := by
    intro hx
    rcases (mem_split_strip_iff.mp hxbar_strip) with ⟨_, hlt⟩
    have hupper : (s.π0 : ℝ) + 1 ≤ split_dot s.π xbar := by
      simpa [U] using (mem_split_branch_upper_iff.mp hx).2
    linarith
  have hxbar_hull : xbar ∈ convexHull ℝ (L ∪ U) := by
    simpa only [split_polyhedron, split_hull, L, U, primal_feasible_region, primal_feasible_region]
      using hxbar
  have hL_nonempty : L.Nonempty := by
    by_contra hL_empty
    have hUnion : L ∪ U = U := by
      ext x
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact False.elim (hL_empty ⟨x, hx⟩)
        · exact hx
      · intro hx
        exact Or.inr hx
    have hxbar_upper : xbar ∈ U := by
      have : xbar ∈ convexHull ℝ U := by
        simpa [hUnion] using hxbar_hull
      simpa [convexHull_eq_self.2 hU_convex] using this
    exact hxbar_not_upper hxbar_upper
  have hU_nonempty : U.Nonempty := by
    by_contra hU_empty
    have hUnion : L ∪ U = L := by
      ext x
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact hx
        · exact False.elim (hU_empty ⟨x, hx⟩)
      · intro hx
        exact Or.inl hx
    have hxbar_lower : xbar ∈ L := by
      have : xbar ∈ convexHull ℝ L := by
        simpa [hUnion] using hxbar_hull
      simpa [convexHull_eq_self.2 hL_convex] using this
    exact hxbar_not_lower hxbar_lower
  have hxbar_join : xbar ∈ convexJoin ℝ L U := by
    rw [hL_convex.convexHull_union hU_convex hL_nonempty hU_nonempty] at hxbar_hull
    exact hxbar_hull
  rcases mem_convexJoin.mp hxbar_join with ⟨xlower0, hxlower0, xupper0, hxupper0, hxbar_seg⟩
  rw [segment_eq_image_lineMap] at hxbar_seg
  rcases hxbar_seg with ⟨t, ht, hline⟩
  have ht_ne_zero : t ≠ 0 := by
    intro ht0
    have hxbar_eq : xbar = xlower0 := by
      simpa [ht0] using hline.symm
    apply hxbar_not_lower
    simpa [hxbar_eq, L] using hxlower0
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    have hxbar_eq : xbar = xupper0 := by
      simpa [ht1] using hline.symm
    apply hxbar_not_upper
    simpa [hxbar_eq, U] using hxupper0
  have ht_pos : 0 < t := by
    exact lt_of_le_of_ne ht.1 (by simpa using ht_ne_zero.symm)
  have ht_lt_one : t < 1 := by
    exact lt_of_le_of_ne ht.2 (by simpa using ht_ne_one)
  exact ⟨xlower0, xupper0, t, by
    simpa [L] using hxlower0, by
    simpa [U] using hxupper0, ⟨ht_pos, ht_lt_one⟩, hline.symm⟩

/-- If `xbar` is an affine combination with weight `δ ∈ (0, 1)` on `xtilde` and the
other point belongs to the lower split branch, then the slack at `xtilde` is bounded
coordinatewise by `δ⁻¹` times the slack at `xbar`. -/
private theorem upper_slack_bound_of_boundary_branch_pair
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I)
    (xbar xlower xtilde : Fin n → ℝ)
    (δ : ℝ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hxlower : xlower ∈ split_branch_lower (primal_feasible_region A b) s.π s.π0)
    (hxbar_repr :
      xbar = (1 - δ) • xlower + δ • xtilde) :
    b - A *ᵥ xtilde ≤ δ⁻¹ • (b - A *ᵥ xbar) := by
  have hxbar_line : xbar = AffineMap.lineMap xlower xtilde δ := by
    simpa [AffineMap.lineMap_apply_module] using hxbar_repr
  have hxlower_poly : A *ᵥ xlower ≤ b := by
    exact (mem_primal_feasible_region_iff A b xlower).mp (mem_split_branch_lower_iff.mp hxlower).1
  have hslack :
      b - A *ᵥ xbar =
        (1 - δ) • (b - A *ᵥ xlower) + δ • (b - A *ᵥ xtilde) := by
    rw [hxbar_line]
    exact primal_slack_lineMap A b xlower xtilde δ
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  intro i
  have hlower_nonneg : 0 ≤ (b - A *ᵥ xlower) i := by
    simpa using sub_nonneg.mpr (hxlower_poly i)
  have hscaled : δ * (b - A *ᵥ xtilde) i ≤ (b - A *ᵥ xbar) i := by
    have hrow := congrFun hslack i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at hrow
    have hOneMinus_nonneg : 0 ≤ 1 - δ := by
      linarith
    have hnonneg_term : 0 ≤ (1 - δ) * (b - A *ᵥ xlower) i := by
      exact mul_nonneg hOneMinus_nonneg hlower_nonneg
    have hdiff_nonneg : 0 ≤ (b - A *ᵥ xbar) i - δ * (b - A *ᵥ xtilde) i := by
      calc
        0 ≤ (1 - δ) * (b - A *ᵥ xlower) i := hnonneg_term
        _ = (b - A *ᵥ xbar) i - δ * (b - A *ᵥ xtilde) i := by
              rw [hrow]
              ring
    exact sub_nonneg.mp hdiff_nonneg
  have hmul := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hδ_pos.le)
  simpa [Pi.smul_apply, hδ_ne, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- A point `xbar` of a split polyhedron in the open strip lies on a chord with feasible
endpoints at split levels `π₀` and `π₀ + 1`. The weight on the upper endpoint is
`split_dot s.π xbar - (s.π0 : ℝ)`. -/
lemma exists_boundary_chord_of_mem_split_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I)
    (xbar : Fin n → ℝ)
    (hxbar_strip : xbar ∈ split_strip s.π s.π0)
    (hxbar : xbar ∈ split_polyhedron A b s) :
    ∃ xlower xtilde : Fin n → ℝ,
      xlower ∈ split_branch_lower (primal_feasible_region A b) s.π s.π0 ∧
      split_dot s.π xlower = (s.π0 : ℝ) ∧
      xtilde ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 ∧
      split_dot s.π xtilde = (s.π0 : ℝ) + 1 ∧
      xbar =
        (1 - (split_dot s.π xbar - (s.π0 : ℝ))) • xlower +
          (split_dot s.π xbar - (s.π0 : ℝ)) • xtilde := by
  -- First extract a lower-to-upper chord from the split hull, then move its
  -- endpoints to the boundary levels `π₀` and `π₀ + 1` on the same line.
  rcases exists_branch_chord_of_mem_split_polyhedron A b s xbar hxbar_strip hxbar with
    ⟨xlower0, xupper0, t, hxlower0, hxupper0, ht, hxbar_line⟩
  let δ : ℝ := split_dot s.π xbar - (s.π0 : ℝ)
  let α : ℝ :=
    ((s.π0 : ℝ) - split_dot s.π xlower0) /
      (split_dot s.π xupper0 - split_dot s.π xlower0)
  let β : ℝ :=
    (((s.π0 : ℝ) + 1) - split_dot s.π xlower0) /
      (split_dot s.π xupper0 - split_dot s.π xlower0)
  let xlower : Fin n → ℝ := AffineMap.lineMap xlower0 xupper0 α
  let xtilde : Fin n → ℝ := AffineMap.lineMap xlower0 xupper0 β
  have hxlower0_poly : xlower0 ∈ primal_feasible_region A b := (mem_split_branch_lower_iff.mp hxlower0).1
  have hxupper0_poly : xupper0 ∈ primal_feasible_region A b := (mem_split_branch_upper_iff.mp hxupper0).1
  have hxlower0_split : split_dot s.π xlower0 ≤ (s.π0 : ℝ) :=
    (mem_split_branch_lower_iff.mp hxlower0).2
  have hxupper0_split : (s.π0 : ℝ) + 1 ≤ split_dot s.π xupper0 :=
    (mem_split_branch_upper_iff.mp hxupper0).2
  have hδ_bounds : 0 < δ ∧ δ < 1 := by
    rcases mem_split_strip_iff.mp hxbar_strip with ⟨hleft, hright⟩
    constructor
    · dsimp [δ]
      linarith
    · dsimp [δ]
      linarith
  have hden_pos : 0 < split_dot s.π xupper0 - split_dot s.π xlower0 := by
    linarith
  have hden_ne : split_dot s.π xupper0 - split_dot s.π xlower0 ≠ 0 := ne_of_gt hden_pos
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg (by linarith) hden_pos.le
  have hα_le_one : α ≤ 1 := by
    dsimp [α]
    have hnum_le :
        (s.π0 : ℝ) - split_dot s.π xlower0 ≤
          split_dot s.π xupper0 - split_dot s.π xlower0 := by
      linarith
    exact (div_le_iff₀ hden_pos).2 (by simpa using hnum_le)
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    exact div_nonneg (by linarith) hden_pos.le
  have hβ_le_one : β ≤ 1 := by
    dsimp [β]
    have hnum_le :
        ((s.π0 : ℝ) + 1) - split_dot s.π xlower0 ≤
          split_dot s.π xupper0 - split_dot s.π xlower0 := by
      linarith
    exact (div_le_iff₀ hden_pos).2 (by simpa using hnum_le)
  have hxlower_poly : xlower ∈ primal_feasible_region A b := by
    -- The boundary lower point stays in the ambient polyhedron because it lies on the raw chord.
    dsimp [xlower]
    simpa [AffineMap.lineMap_apply_module] using
      (convex_primal_feasible_region A b) hxlower0_poly hxupper0_poly
        (sub_nonneg.mpr hα_le_one) hα_nonneg (by linarith)
  have hxtilde_poly : xtilde ∈ primal_feasible_region A b := by
    -- The boundary upper point is another convex combination of the same raw chord endpoints.
    dsimp [xtilde]
    simpa [AffineMap.lineMap_apply_module] using
      (convex_primal_feasible_region A b) hxlower0_poly hxupper0_poly
        (sub_nonneg.mpr hβ_le_one) hβ_nonneg (by linarith)
  have hxlower_split_eq : split_dot s.π xlower = (s.π0 : ℝ) := by
    -- Evaluating the split functional along the chord fixes the lower boundary point at `π₀`.
    dsimp [xlower, α]
    rw [Split.dot_lineMap]
    field_simp [hden_ne]
    ring
  have hxtilde_split_eq : split_dot s.π xtilde = (s.π0 : ℝ) + 1 := by
    -- The same one-dimensional normalization fixes the upper boundary point at `π₀ + 1`.
    dsimp [xtilde, β]
    rw [Split.dot_lineMap]
    field_simp [hden_ne]
    ring
  have hxbar_split_line :
      split_dot s.π xbar =
        (1 - t) * split_dot s.π xlower0 + t * split_dot s.π xupper0 := by
    simpa [hxbar_line] using Split.dot_lineMap s xlower0 xupper0 t
  have hδ_formula :
      δ = t * (split_dot s.π xupper0 - split_dot s.π xlower0) +
        (split_dot s.π xlower0 - (s.π0 : ℝ)) := by
    dsimp [δ]
    rw [hxbar_split_line]
    ring
  have ht_formula : (1 - δ) * α + δ * β = t := by
    calc
      (1 - δ) * α + δ * β
          = (((s.π0 : ℝ) - split_dot s.π xlower0) + δ) /
              (split_dot s.π xupper0 - split_dot s.π xlower0) := by
              dsimp [α, β]
              field_simp [hden_ne]
              ring
      _ = t := by
            rw [hδ_formula]
            field_simp [hden_ne]
            ring
  have hxbar_boundary :
      xbar = AffineMap.lineMap xlower xtilde δ := by
    -- The boundary points stay on the original line, and the strip value `δ` is exactly the new
    -- line parameter between them.
    calc
      xbar = AffineMap.lineMap xlower0 xupper0 t := hxbar_line
      _ = AffineMap.lineMap xlower0 xupper0 ((1 - δ) * α + δ * β) := by
            rw [ht_formula]
      _ = AffineMap.lineMap xlower xtilde δ := by
            ext i
            simp [xlower, xtilde, AffineMap.lineMap_apply_module]
            ring_nf
  have hxlower_mem : xlower ∈ split_branch_lower (primal_feasible_region A b) s.π s.π0 := by
    refine (mem_split_branch_lower_iff).2 ⟨hxlower_poly, ?_⟩
    simp [hxlower_split_eq]
  have hxtilde_mem : xtilde ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 := by
    refine (mem_split_branch_upper_iff).2 ⟨hxtilde_poly, ?_⟩
    simp [hxtilde_split_eq]
  refine ⟨xlower, xtilde, hxlower_mem, hxlower_split_eq, hxtilde_mem, hxtilde_split_eq, ?_⟩
  simpa [δ, AffineMap.lineMap_apply_module] using hxbar_boundary

/-- For `xbar` in the open split strip, membership in the split polyhedron is equivalent
to the existence of an upper-branch point whose coordinatewise slack is bounded above by
the slack at `xbar` scaled by the inverse of its offset from the lower split boundary. -/
theorem mem_split_polyhedron_iff_exists_upper_point
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Split I)
    (xbar : Fin n → ℝ)
    (hxbar_strip : xbar ∈ split_strip s.π s.π0) :
    xbar ∈ split_polyhedron A b s ↔
      ∃ xtilde : Fin n → ℝ,
        xtilde ∈ split_branch_upper (primal_feasible_region A b) s.π s.π0 ∧
          b - A *ᵥ xtilde ≤ (split_dot s.π xbar - (s.π0 : ℝ))⁻¹ • (b - A *ᵥ xbar) := by
  let δ : ℝ := split_dot s.π xbar - (s.π0 : ℝ)
  have hδ_pos : 0 < δ := by
    simpa [δ] using (mem_split_strip_iff.mp hxbar_strip).1
  have hδ_lt_one : δ < 1 := by
    rcases mem_split_strip_iff.mp hxbar_strip with ⟨hleft, hright⟩
    dsimp [δ]
    linarith
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  constructor
  · intro hxbar
    rcases exists_boundary_chord_of_mem_split_polyhedron A b s xbar hxbar_strip hxbar with
      ⟨xlower, xtilde, hxlower, _, hxtilde, _, hxbar_repr⟩
    refine ⟨xtilde, hxtilde, ?_⟩
    exact upper_slack_bound_of_boundary_branch_pair A b s xbar xlower xtilde δ
      hδ_pos hδ_lt_one hxlower (by simpa [δ] using hxbar_repr)
  · rintro ⟨xtilde, hxtilde, hxtilde_slack⟩
    let xlower : Fin n → ℝ := xbar + (δ / (1 - δ)) • (xbar - xtilde)
    have hxtilde_slack' : b - A *ᵥ xtilde ≤ δ⁻¹ • (b - A *ᵥ xbar) := by
      simpa [δ] using hxtilde_slack
    have hOneMinus_pos : 0 < 1 - δ := by
      linarith
    have hxbar_repr : xbar = (1 - δ) • xlower + δ • xtilde := by
      -- The affine combination places `xbar` on the chord from the new lower point to `xtilde`.
      ext i
      dsimp [xlower]
      field_simp [hδ_ne, sub_ne_zero.mpr (ne_of_gt hOneMinus_pos)]
      ring
    have hxbar_line : xbar = AffineMap.lineMap xlower xtilde δ := by
      simpa [AffineMap.lineMap_apply_module] using hxbar_repr
    have hxtilde_split : (s.π0 : ℝ) + 1 ≤ split_dot s.π xtilde :=
      (mem_split_branch_upper_iff.mp hxtilde).2
    have hxbar_split_eq : split_dot s.π xbar = (s.π0 : ℝ) + δ := by
      dsimp [δ]
      ring
    have hxbar_split_line :
        split_dot s.π xbar = (1 - δ) * split_dot s.π xlower + δ * split_dot s.π xtilde := by
      simpa [hxbar_line] using Split.dot_lineMap s xlower xtilde δ
    have hxlower_split : split_dot s.π xlower ≤ (s.π0 : ℝ) := by
      nlinarith [hxbar_split_line, hxtilde_split]
    have hslack_line :
        b - A *ᵥ xbar =
          (1 - δ) • (b - A *ᵥ xlower) + δ • (b - A *ᵥ xtilde) := by
      rw [hxbar_line]
      exact primal_slack_lineMap A b xlower xtilde δ
    have hxlower_poly : xlower ∈ primal_feasible_region A b := by
      -- The slack inequality says the residual left after removing the `δ`-fraction of `xtilde`
      -- is nonnegative, so the constructed lower point is feasible.
      rw [mem_primal_feasible_region_iff]
      intro i
      have hscaled : δ * (b - A *ᵥ xtilde) i ≤ (b - A *ᵥ xbar) i := by
        have hmul := mul_le_mul_of_nonneg_left (hxtilde_slack' i) hδ_pos.le
        simpa [Pi.smul_apply, hδ_ne, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hrow := congrFun hslack_line i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at hrow
      have hnonneg_mul : 0 ≤ (1 - δ) * (b - A *ᵥ xlower) i := by
        have hdiff_nonneg : 0 ≤ (b - A *ᵥ xbar) i - δ * (b - A *ᵥ xtilde) i := by
          exact sub_nonneg.mpr hscaled
        calc
          0 ≤ (b - A *ᵥ xbar) i - δ * (b - A *ᵥ xtilde) i := hdiff_nonneg
          _ = (1 - δ) * (b - A *ᵥ xlower) i := by
                rw [hrow]
                ring
      have hlower_nonneg : 0 ≤ (b - A *ᵥ xlower) i := by
        by_contra hneg
        have hneg' : (b - A *ᵥ xlower) i < 0 := lt_of_not_ge hneg
        have hmul_neg : (1 - δ) * (b - A *ᵥ xlower) i < 0 := by
          exact mul_neg_of_pos_of_neg hOneMinus_pos hneg'
        linarith
      exact sub_nonneg.mp hlower_nonneg
    have hxlower_mem : xlower ∈ split_branch_lower (primal_feasible_region A b) s.π s.π0 := by
      exact (mem_split_branch_lower_iff).2 ⟨hxlower_poly, hxlower_split⟩
    have hxbar_seg : xbar ∈ segment ℝ xlower xtilde := by
      rw [segment_eq_image_lineMap]
      exact ⟨δ, ⟨le_of_lt hδ_pos, le_of_lt hδ_lt_one⟩, hxbar_line.symm⟩
    rw [mem_split_polyhedron_iff, split_hull]
    exact
      (segment_subset_convexHull
        (s := split_branch_lower (primal_feasible_region A b) s.π s.π0 ∪
          split_branch_upper (primal_feasible_region A b) s.π s.π0)
        (x := xlower) (y := xtilde) (Or.inl hxlower_mem) (Or.inr hxtilde)) hxbar_seg

end

/-- The convex hull of the mixed-integer feasible set is contained in every split polyhedron. -/
theorem convexHull_mixed_integer_feasible_set_subset_split_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (s : Split I) :
    convexHull ℝ (mixed_integer_feasible_set A b I) ⊆ split_polyhedron A b s := by
  -- The mixed-integer set already lies in the split-branch union, so its convex hull lies in the
  -- convex hull of that union.
  simpa [split_polyhedron, split_hull] using
    convexHull_mono (mixed_integer_feasible_set_subset_split_union A b I s)

/-- An inequality `α x ≤ β` is a split inequality for `(A, b, I)` if
there exists a split `s` such that the inequality is valid for both split sets `Π₁` and `Π₂`. -/
@[expose] def IsSplitInequality
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) : Prop :=
  ∃ s : Split I,
    is_valid_inequality
      (split_branch_lower (primal_feasible_region A b) s.π s.π0 ∪
        split_branch_upper (primal_feasible_region A b) s.π s.π0)
      α β

/-- A split inequality is equivalently an inequality valid for `P^(π, π₀)` for some split
`(π, π₀)`. -/
theorem isSplitInequality_iff_valid_on_split_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) :
    IsSplitInequality A b I α β ↔
      ∃ s : Split I, is_valid_inequality (split_polyhedron A b s) α β := by
  constructor
  · intro hsplit
    rcases hsplit with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    simpa [IsSplitInequality, split_polyhedron, split_hull] using
      (is_valid_inequality_convexHull_iff
        (S := split_branch_lower (primal_feasible_region A b) s.π s.π0 ∪
          split_branch_upper (primal_feasible_region A b) s.π s.π0)
        (α := α) (β := β)).2 hs
  · intro hvalid
    rcases hvalid with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    simpa [IsSplitInequality, split_polyhedron, split_hull] using
      (is_valid_inequality_convexHull_iff
        (S := split_branch_lower (primal_feasible_region A b) s.π s.π0 ∪
          split_branch_upper (primal_feasible_region A b) s.π s.π0)
        (α := α) (β := β)).1 hs

/-- The split closure of `P = {x : ℝ^n | A x ≤ b}` relative to the
integer-coordinate set `I` is the intersection of `P` with the split polyhedra `P^(π, π₀)` over
all supported nonzero splits for `I`. Zero normals contribute only `P` itself. -/
@[expose] def splitClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  primal_feasible_region A b ∩ ⋂ s : Split I, split_polyhedron A b s

/-- Membership in the split closure means belonging to the ambient polyhedron and to every split
polyhedron cut out by supported nonzero split data on `I`. -/
@[simp] theorem mem_splitClosure_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ splitClosure A b I ↔
      x ∈ primal_feasible_region A b ∧ ∀ s : Split I, x ∈ split_polyhedron A b s := by
  simp [splitClosure]

/-- The matrix split closure equals the mixed-integer split closure of its feasible region.
The record-indexed splits correspond to supported nonzero normals paired with integer thresholds. -/
theorem splitClosure_eq_mixed_integer_split_closure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    splitClosure A b I = mixed_integer_split_closure (primal_feasible_region A b) I := by
  ext x
  rw [mem_splitClosure_iff, mem_mixed_integer_split_closure_iff]
  constructor
  · rintro ⟨hx, hsplit⟩
    refine ⟨hx, ?_⟩
    intro π π0
    exact hsplit (Split.ofSupportedNormal π π0)
  · rintro ⟨hx, hsplit⟩
    refine ⟨hx, ?_⟩
    intro s
    exact hsplit ⟨s.π, s.nonzero, s.zero_on_continuous⟩ s.π0

/-- The convex hull of the mixed-integer feasible set is contained in the split closure. -/
theorem convexHull_mixed_integer_feasible_set_subset_splitClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    convexHull ℝ (mixed_integer_feasible_set A b I) ⊆ splitClosure A b I := by
  intro x hx
  -- Membership in the split closure is the ambient-polyhedron condition plus all split-hull
  -- conditions.
  rw [mem_splitClosure_iff]
  constructor
  · -- The whole mixed-integer feasible set lies in `primal_feasible_region A b`, and that ambient
    -- polyhedron is convex.
    have hsubset :
        mixed_integer_feasible_set A b I ⊆ primal_feasible_region A b := by
      intro y hy
      exact (mem_mixed_integer_feasible_set_iff A b I y).1 hy |>.1
    exact convexHull_min hsubset (convex_primal_feasible_region A b) hx
  · -- Every split polyhedron already contains the convex hull of the mixed-integer feasible set.
    intro s
    exact convexHull_mixed_integer_feasible_set_subset_split_polyhedron A b I s hx

/-- The split closure is contained in the original polyhedron `P = {x : ℝ^n | A x ≤ b}`. -/
theorem splitClosure_subset_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    splitClosure A b I ⊆ primal_feasible_region A b := by
  intro x hx
  -- The ambient polyhedron is the first conjunct in the split-closure definition.
  exact (mem_splitClosure_iff A b I x).1 hx |>.1

/-- A split `(π, π₀)` is two-sided for `P` if `π ≠ 0` and both split branches
`P ∩ {x | π x ≤ π₀}` and `P ∩ {x | π₀ + 1 ≤ π x}` are nonempty. -/
structure TwoSideSplit
    {n : ℕ}
    (P : Set (Fin n → ℝ)) where
  π : Fin n → ℤ
  π0 : ℤ
  nonzero : π ≠ 0
  lower_nonempty : Set.Nonempty (split_branch_lower P π π0)
  upper_nonempty : Set.Nonempty (split_branch_upper P π π0)

/-- The two-side-split closure of `P`: intersect `P` with the split hulls coming only from
two-sided splits, excluding one-side splits whose lower or upper branch is empty. -/
@[expose] def two_side_split_closure
    {n : ℕ}
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ⋂ s : TwoSideSplit P, split_hull P s.π s.π0

/-- Membership in `two_side_split_closure P` means belonging to `P` and to every split hull
coming from a two-sided split of `P`. -/
@[simp] theorem mem_two_side_split_closure_iff
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ two_side_split_closure P ↔
      x ∈ P ∧ ∀ s : TwoSideSplit P, x ∈ split_hull P s.π s.π0 := by
  simp [two_side_split_closure]

/-- Negating the split vector flips the sign of `split_dot`. -/
lemma split_dot_neg
    (π : Fin n → ℤ)
    (x : Fin n → ℝ) :
    split_dot (-π) x = -split_dot π x := by
  -- Rewrite both dot products as finite sums and negate termwise.
  rw [split_dot_eq_sum, split_dot_eq_sum]
  simp

private theorem split_branch_lower_neg_eq
    (P : Set (Fin n → ℝ)) (π : Fin n → ℤ) (π0 : ℤ) :
    split_branch_lower P (-π) (-π0 - 1) = split_branch_upper P π π0 := by
  ext x
  rw [mem_split_branch_lower_iff, mem_split_branch_upper_iff, split_dot_neg]
  push_cast
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩

private theorem split_branch_upper_neg_eq
    (P : Set (Fin n → ℝ)) (π : Fin n → ℤ) (π0 : ℤ) :
    split_branch_upper P (-π) (-π0 - 1) = split_branch_lower P π π0 := by
  ext x
  rw [mem_split_branch_upper_iff, mem_split_branch_lower_iff, split_dot_neg]
  push_cast
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩

/-- Reversing the normal and changing the threshold from `π₀` to `-π₀ - 1`
exchanges the two branches and preserves their convex hull. -/
theorem split_hull_neg_eq
    (P : Set (Fin n → ℝ)) (π : Fin n → ℤ) (π0 : ℤ) :
    split_hull P (-π) (-π0 - 1) = split_hull P π π0 := by
  rw [split_hull, split_hull, split_branch_lower_neg_eq, split_branch_upper_neg_eq, Set.union_comm]

/-- Reverse a two-sided split by negating its normal and exchanging its lower and upper branches
at the new threshold `-π₀ - 1`. -/
@[expose] def TwoSideSplit.reverse {P : Set (Fin n → ℝ)} (s : TwoSideSplit P) :
    TwoSideSplit P where
  π := -s.π
  π0 := -s.π0 - 1
  nonzero := neg_ne_zero.mpr s.nonzero
  lower_nonempty := by
    rw [split_branch_lower_neg_eq]
    exact s.upper_nonempty
  upper_nonempty := by
    rw [split_branch_upper_neg_eq]
    exact s.lower_nonempty

/-- A point with an integral split value already lies in the split hull
because it belongs to one side of the split disjunction. -/
lemma integral_split_value_mem_split_hull
    {P : Set (Fin n → ℝ)}
    {x : Fin n → ℝ}
    {π : Fin n → ℤ}
    {π0 m : ℤ}
    (hxP : x ∈ P)
    (hxm : split_dot π x = (m : ℝ)) :
    x ∈ split_hull P π π0 := by
  -- The integer split value is either at most `π₀` or at least `π₀ + 1`, so `x` lies in one
  -- branch and hence in the convex hull of the branch union.
  have hUnion :
      x ∈ split_branch_lower P π π0 ∪
        split_branch_upper P π π0 := by
    by_cases hm : m ≤ π0
    · left
      have hm' : split_dot π x ≤ (π0 : ℝ) := by
        simpa [hxm] using hm
      exact (mem_split_branch_lower_iff).2 ⟨hxP, hm'⟩
    · right
      have hm' : π0 + 1 ≤ m := by
        omega
      have hm'' : (π0 : ℝ) + 1 ≤ split_dot π x := by
        have hm''' : ((π0 + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm'
        simpa [hxm] using hm'''
      exact (mem_split_branch_upper_iff).2 ⟨hxP, hm''⟩
  exact subset_convexHull ℝ _ hUnion

/-- A point in `P` that is integral on `I` belongs to the hull of every split supported on
`I`. -/
theorem Split.mem_split_hull_of_integral_coordinates
    {I : Finset (Fin n)} (s : Split I)
    {P : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hxP : x ∈ P) (hxInt : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) :
    x ∈ split_hull P s.π s.π0 := by
  obtain ⟨z, hz⟩ := split_dot_integral_of_integral_coordinates I s hxInt
  exact integral_split_value_mem_split_hull hxP hz

/-- The split closure relative to a set of integer coordinates `I` is the intersection of
`P` with the split hulls for all supported nonzero splits. -/
@[expose] def IntegerCoordinateSet.splitClosure
    (I : Set (Fin n))
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ⋂ s : Split I.toFinite.toFinset, P^(s.π, s.π0)

/-- Membership in the split closure relative to `I` means belonging to `P` and to every
split hull whose nonzero integer normal is supported on `I`. -/
@[simp] theorem IntegerCoordinateSet.mem_splitClosure_iff
    (I : Set (Fin n))
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ IntegerCoordinateSet.splitClosure I P ↔
      x ∈ P ∧ ∀ s : Split I.toFinite.toFinset, x ∈ P^(s.π, s.π0) := by
  simp [IntegerCoordinateSet.splitClosure]

/-- Every point of `P` that is integral on the selected coordinates `I` survives one split
closure step relative to `I`. -/
theorem IntegerCoordinateSet.mem_splitClosure_of_integral_coordinates
    (I : Set (Fin n)) {P : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hxP : x ∈ P) (hxInt : ∀ j ∈ I.toFinite.toFinset, ∃ z : ℤ, x j = (z : ℝ)) :
    x ∈ IntegerCoordinateSet.splitClosure I P := by
  rw [IntegerCoordinateSet.mem_splitClosure_iff]
  exact ⟨hxP, fun s ↦ s.mem_split_hull_of_integral_coordinates hxP hxInt⟩

/-- Every iterate of the split closure relative to `I` of a convex initial set `P` is convex. -/
theorem IntegerCoordinateSet.convex_iterate_splitClosure
    (I : Set (Fin n)) {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) (k : ℕ) :
    Convex ℝ ((IntegerCoordinateSet.splitClosure I)^[k] P) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply] using hP
  | succ k ih =>
      rw [Function.iterate_succ_apply', IntegerCoordinateSet.splitClosure]
      exact ih.inter (convex_iInter fun _ ↦ convex_convexHull ℝ _)

/-- The split closure indexed by a set of integer coordinates agrees with the finite-set
closure indexed by the supported nonzero normals and all integer thresholds. -/
theorem IntegerCoordinateSet.splitClosure_eq_mixed_integer_split_closure
    (I : Set (Fin n)) (P : Set (Fin n → ℝ)) :
    IntegerCoordinateSet.splitClosure I P = mixed_integer_split_closure P I.toFinite.toFinset := by
  ext x
  rw [IntegerCoordinateSet.mem_splitClosure_iff, mem_mixed_integer_split_closure_iff]
  constructor
  · rintro ⟨hx, hsplit⟩
    refine ⟨hx, ?_⟩
    intro π π0
    exact hsplit (Split.ofSupportedNormal π π0)
  · rintro ⟨hx, hsplit⟩
    refine ⟨hx, ?_⟩
    intro s
    exact hsplit ⟨s.π, s.nonzero, s.zero_on_continuous⟩ s.π0

/-- On the feasible region of `A x ≤ b`, the split closure indexed by a set of coordinates
agrees with the matrix split closure indexed by the corresponding finite set. -/
theorem IntegerCoordinateSet.splitClosure_primal_feasible_region
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n)) :
    IntegerCoordinateSet.splitClosure I (primal_feasible_region A b) =
      _root_.splitClosure A b I.toFinite.toFinset := by
  rfl

/-- A point belongs to the set-indexed split closure of the feasible region of `A x ≤ b`
exactly when it belongs to the matrix split closure for the corresponding finite set. -/
theorem IntegerCoordinateSet.mem_splitClosure_primal_feasible_region_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin n))
    (x : Fin n → ℝ) :
    x ∈ IntegerCoordinateSet.splitClosure I (primal_feasible_region A b) ↔
      x ∈ _root_.splitClosure A b I.toFinite.toFinset := by
  rw [IntegerCoordinateSet.splitClosure_primal_feasible_region]
