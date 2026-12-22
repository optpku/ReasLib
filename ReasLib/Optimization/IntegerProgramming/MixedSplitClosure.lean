/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.MixedInteger
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed-integer split hulls and closures

A split uses an integer linear form on the integer block and two consecutive
integer thresholds. The split hull is the convex hull of the two parts of the
set on opposite sides of the resulting open slab. Concatenating the two
coordinate blocks sends it to the ordinary split hull with zero coefficients
on the continuous block.

The mixed split closure intersects these hulls over all nonzero integer
normals and integer thresholds. With an empty integer block the family is
empty and the closure is the whole space.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.
-/

open scoped Matrix

public section

variable {nI nC : ℕ}

/-- The mixed split hull `P^(π, π₀)` is the convex hull of the two split branches cut out by the
integer-block split data `(π, π₀)` on `P ⊆ ℝ^I × ℝ^C`. -/
@[expose] def mixed_split_hull
    (P : Set (MixedRealPoint nI nC))
    (π : Fin nI → ℤ)
    (π0 : ℤ) : Set (MixedRealPoint nI nC) :=
  convexHull ℝ
    ({xy : MixedRealPoint nI nC |
        xy ∈ P ∧ (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ xy.1 ≤ (π0 : ℝ)} ∪
      {xy : MixedRealPoint nI nC |
        xy ∈ P ∧ (π0 : ℝ) + 1 ≤ (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ xy.1})

/-- In the matrix presentation `P = {(x, y) | A x + G y ≤ b}`, the canonical mixed split hull
`mixed_split_hull P π π₀` for `P = real_mixed_polyhedron A G b` unfolds to the two matrix-defined
split branches. -/
theorem mixedSplitHull_realMixedPolyhedron
    {m nI nC : ℕ}
    (A : Matrix (Fin m) (Fin nI) ℝ)
    (G : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (π : Fin nI → ℤ)
    (π0 : ℤ) :
    mixed_split_hull (real_mixed_polyhedron A G b) π π0 =
      convexHull ℝ
        ({xy : MixedRealPoint nI nC |
            A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧
              Int.realDotProduct π xy.1 ≤ (π0 : ℝ)} ∪
          {xy : MixedRealPoint nI nC |
            A *ᵥ xy.1 + G *ᵥ xy.2 ≤ b ∧
              (π0 : ℝ) + 1 ≤ Int.realDotProduct π xy.1}) := by
  rw [mixed_split_hull]
  congr 1
  ext xy
  simp [Int.realDotProduct, mem_real_mixed_polyhedron_iff]

/-- Concatenation sends the lower mixed split branch to the flat lower branch with
the same threshold and the normal extended by zero. -/
private theorem appendEquiv_image_mixed_split_branch_lower
    (P : Set (MixedRealPoint nI nC))
    (π : Fin nI → ℤ)
    (π0 : ℤ) :
    Fin.appendEquiv nI nC ''
        {xy : MixedRealPoint nI nC |
          xy ∈ P ∧ (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ xy.1 ≤ (π0 : ℝ)} =
      split_branch_lower
        (Fin.appendEquiv nI nC '' P)
        (Fin.append π (fun _ : Fin nC ↦ (0 : ℤ))) π0 := by
  ext u
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    refine (mem_split_branch_lower_iff).2 ?_
    refine ⟨⟨xy, hxy.1, rfl⟩, ?_⟩
    simpa [Int.realDotProduct, dotProduct, Fin.sum_univ_add] using hxy.2
  · intro hu
    rcases (mem_split_branch_lower_iff).1 hu with ⟨huP, huπ⟩
    rcases huP with ⟨xy, hxyP, rfl⟩
    refine ⟨xy, ⟨hxyP, ?_⟩, rfl⟩
    simpa [Int.realDotProduct, dotProduct, Fin.sum_univ_add] using huπ

/-- Concatenation sends the upper mixed split branch to the flat upper branch with
the same threshold and the normal extended by zero. -/
private theorem appendEquiv_image_mixed_split_branch_upper
    (P : Set (MixedRealPoint nI nC))
    (π : Fin nI → ℤ)
    (π0 : ℤ) :
    Fin.appendEquiv nI nC ''
        {xy : MixedRealPoint nI nC |
          xy ∈ P ∧ (π0 : ℝ) + 1 ≤ (fun i : Fin nI ↦ (π i : ℝ)) ⬝ᵥ xy.1} =
      split_branch_upper
        (Fin.appendEquiv nI nC '' P)
        (Fin.append π (fun _ : Fin nC ↦ (0 : ℤ))) π0 := by
  ext u
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    refine (mem_split_branch_upper_iff).2 ?_
    refine ⟨⟨xy, hxy.1, rfl⟩, ?_⟩
    simpa [Int.realDotProduct, dotProduct, Fin.sum_univ_add] using hxy.2
  · intro hu
    rcases (mem_split_branch_upper_iff).1 hu with ⟨huP, huπ⟩
    rcases huP with ⟨xy, hxyP, rfl⟩
    refine ⟨xy, ⟨hxyP, ?_⟩, rfl⟩
    simpa [Int.realDotProduct, dotProduct, Fin.sum_univ_add] using huπ

/-- Flattening by `Fin.appendEquiv` turns the mixed split hull into the flat split hull
with zero-extended normal `Fin.append π 0` on `ℝ^(nI + nC)`. -/
theorem appendEquiv_image_mixed_split_hull
    (P : Set (MixedRealPoint nI nC))
    (π : Fin nI → ℤ)
    (π0 : ℤ) :
    Fin.appendEquiv nI nC '' mixed_split_hull P π π0 =
      split_hull
        (Fin.appendEquiv nI nC '' P)
        (Fin.append π (fun _ : Fin nC ↦ (0 : ℤ))) π0 := by
  rw [mixed_split_hull, split_hull, Fin.isLinearMap_appendEquiv.image_convexHull, Set.image_union,
    appendEquiv_image_mixed_split_branch_lower, appendEquiv_image_mixed_split_branch_upper]

/-- The mixed split closure `P^split` is the intersection of `P^(π, π₀)` over all nonzero
integral split vectors on the integer block and all integral right-hand sides. -/
@[expose] def IntegerBlock.splitClosure
    (P : Set (MixedRealPoint nI nC)) : Set (MixedRealPoint nI nC) :=
  ⋂ π : {π : Fin nI → ℤ // π ≠ 0}, ⋂ π0 : ℤ, mixed_split_hull P π.1 π0

/-- Membership in `IntegerBlock.splitClosure P` means belonging to every mixed split hull
`P^(π, π₀)` defined by nonzero integral split data on the integer block. -/
theorem IntegerBlock.mem_splitClosure_iff
    (P : Set (MixedRealPoint nI nC))
    (xy : MixedRealPoint nI nC) :
    xy ∈ IntegerBlock.splitClosure P ↔
      ∀ π : {π : Fin nI → ℤ // π ≠ 0}, ∀ π0 : ℤ, xy ∈ mixed_split_hull P π.1 π0 := by
  simp [IntegerBlock.splitClosure]

/-- When the integer
block is empty, there are no nonzero split vectors and the mixed split closure is universal. -/
theorem IntegerBlock.splitClosure_zero
    (P : Set (MixedRealPoint 0 nC)) :
    IntegerBlock.splitClosure P = Set.univ := by
  -- The indexing subtype of nonzero functions `Fin 0 → ℤ` is empty.
  ext xy
  constructor
  · intro _
    trivial
  · intro _
    rw [IntegerBlock.mem_splitClosure_iff]
    intro π
    exfalso
    apply π.2
    funext i
    exact Fin.elim0 i
