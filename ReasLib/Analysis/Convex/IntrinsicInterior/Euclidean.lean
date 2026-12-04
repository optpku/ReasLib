/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Changyu Zou, Yunxi Duan, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
public import ReasLib.Analysis.Normed.ClosedBall
import Mathlib.Tactic.Linarith
import ReasLib.Algebra.Group.Pointwise.Set
import ReasLib.Analysis.Convex.Topology
import ReasLib.Data.Set.Fin
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.Tactic.NormNum

/-!
# Relative interior in Euclidean space

A point is in the relative interior of a set if some ball about it,
restricted to the affine span, lies in the set. This description agrees
with intrinsic interior, both in Euclidean space and in real coordinates.
For nonempty convex sets, relative interior and closure retain the affine
span and determine one another.

Relative interior commutes with direct sums, and for convex sets it
commutes with linear images and finite Minkowski sums. Finite intersections
and linear preimages have corresponding formulas under a common
relative-interior point condition. The module also relates the relative
interior of a convex set to its projection and sections, and tests
disjointness of intrinsic interiors through Minkowski subtraction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6, 11, and 18.
-/

@[expose] public section

noncomputable section

open scoped Pointwise Topology

/-- The relative interior of a set is its interior in its affine span. A point in the affine
span belongs to the relative interior when a positive translated scaled unit ball about
that point, intersected with the affine span, is contained in the set. -/
def euclideanRelativeInterior (n : Nat) (C : Set (EuclideanSpace Real (Fin n))) :
    Set (EuclideanSpace Real (Fin n)) :=
  {x |
    x ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ((fun y => x + y) '' (ε • euclideanUnitBall n)) ∩
            (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) ⊆ C}

/-- The translated unit-ball description of relative interior agrees with intrinsic interior
in Euclidean space. -/
theorem euclideanRelativeInterior_eq_intrinsicInterior (n : Nat)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanRelativeInterior n C = intrinsicInterior ℝ C := by
  ext x
  rw [mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset]
  change (x ∈ (affineSpan ℝ C : Set _) ∧ ∃ ε : ℝ, 0 < ε ∧
    ((fun y => x + y) '' (ε • euclideanUnitBall n)) ∩ (affineSpan ℝ C : Set _) ⊆ C) ↔ _
  constructor <;> rintro ⟨hx, ε, hε, hsub⟩ <;> refine ⟨hx, ε, hε, ?_⟩
  · rwa [translate_smul_unitBall_eq_closedBall n x ε hε] at hsub
  · rwa [translate_smul_unitBall_eq_closedBall n x ε hε]

/-- The relative interior is contained in the set, which is contained in its closure. -/
theorem euclideanRelativeInterior_subset_closure (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    euclideanRelativeInterior n C ⊆ C ∧ C ⊆ closure C := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior]
  exact ⟨intrinsicInterior_subset, subset_closure⟩

/-- The relative boundary of `C` is the set difference `(cl C) \ (ri C)`. -/
def euclideanRelativeBoundary (n : Nat) (C : Set (EuclideanSpace Real (Fin n))) :
    Set (EuclideanSpace Real (Fin n)) :=
  closure C \ euclideanRelativeInterior n C

/-- A set is relatively open when it equals its relative interior. -/
def euclideanRelativelyOpen (n : Nat) (C : Set (EuclideanSpace Real (Fin n))) : Prop :=
  euclideanRelativeInterior n C = C

/-- If the affine span is the entire Euclidean space, the relative interior equals the interior. -/
theorem euclideanRelativeInterior_eq_interior_of_affineSpan_eq_univ (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n)))
    (hC : (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) = Set.univ) :
    euclideanRelativeInterior n C = interior C := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨hx_aff, ε, hε, hxsub⟩
    have hxsub' :
        (fun y => x + y) '' (ε • euclideanUnitBall n) ⊆ C := by
      intro y hy
      have hy' : y ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
        simp [hC]
      exact hxsub ⟨hy, hy'⟩
    have hx' :
        x ∈ {x | ∃ ε : ℝ, 0 < ε ∧ (fun y => x + y) '' (ε • euclideanUnitBall n) ⊆ C} :=
      ⟨ε, hε, hxsub'⟩
    simpa [euclidean_interior_eq_setOf_exists_thickening] using hx'
  · intro hx
    have hx' :
        x ∈ {x | ∃ ε : ℝ, 0 < ε ∧ (fun y => x + y) '' (ε • euclideanUnitBall n) ⊆ C} := by
      simpa [euclidean_interior_eq_setOf_exists_thickening] using hx
    rcases hx' with ⟨ε, hε, hxsub⟩
    have hx_aff : x ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
      simp [hC]
    refine ⟨hx_aff, ε, hε, ?_⟩
    intro y hy
    exact hxsub hy.1

/-- The relative interior of an affine subspace is the subspace itself. -/
lemma euclideanRelativeInterior_affineSubspace_eq (n : Nat)
    (s : AffineSubspace Real (EuclideanSpace Real (Fin n))) :
    euclideanRelativeInterior n (s : Set (EuclideanSpace Real (Fin n))) = s := by
  ext x; constructor
  · intro hx
    rcases (by
      simpa [euclideanRelativeInterior, AffineSubspace.affineSpan_coe] using hx) with
      ⟨hxmem, -⟩
    exact hxmem
  · intro hx
    have hx' :
        x ∈ (s : Set (EuclideanSpace Real (Fin n))) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ((fun y => x + y) '' (ε • euclideanUnitBall n)) ∩
                (s : Set (EuclideanSpace Real (Fin n))) ⊆ s := by
      refine ⟨hx, ?_⟩
      refine ⟨(1 : Real), by norm_num, ?_⟩
      intro y hy
      exact hy.2
    simpa [euclideanRelativeInterior, AffineSubspace.affineSpan_coe] using hx'

/-- Every affine subspace of Euclidean space is closed. -/
lemma affineSubspace_isClosed (n : Nat)
    (s : AffineSubspace Real (EuclideanSpace Real (Fin n))) :
    IsClosed (s : Set (EuclideanSpace Real (Fin n))) := by
  exact AffineSubspace.closed_of_finiteDimensional (s := s)

/-- An affine subspace equals its relative interior and is closed in ambient Euclidean space. -/
theorem affineSubspace_relativelyOpen_closed (n : Nat)
    (s : AffineSubspace Real (EuclideanSpace Real (Fin n))) :
    euclideanRelativelyOpen n (s : Set (EuclideanSpace Real (Fin n))) ∧
      IsClosed (s : Set (EuclideanSpace Real (Fin n))) := by
  constructor
  · simpa [euclideanRelativelyOpen] using
      (euclideanRelativeInterior_affineSubspace_eq n s)
  · simpa using (affineSubspace_isClosed n s)

/-- The closure of a set is contained in the closure of its affine span, which equals the span. -/
theorem euclidean_closure_subset_closure_affineSpan (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    closure C ⊆ closure (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) ∧
      closure (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) =
        (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
  constructor
  · exact closure_mono (subset_affineSpan (k := Real) (s := C))
  · have hclosed :
        IsClosed (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) :=
      affineSubspace_isClosed n (affineSpan Real C)
    exact hclosed.closure_eq

/-- An affine automorphism of Euclidean space maps the closure of a set to the closure of its image. -/
theorem closure_image_affineEquiv (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (e : EuclideanSpace Real (Fin n) ≃ᵃ[Real] EuclideanSpace Real (Fin n)) :
    closure (e '' C) = e '' closure C := by
  let h := e.toContinuousAffineEquiv.toHomeomorph
  change closure (h '' C) = h '' closure C
  exact (h.image_closure C).symm

/-- An affine automorphism of Euclidean space maps the relative interior of a set to
the relative interior of its image. -/
theorem euclideanRelativeInterior_image_affineEquiv (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n)))
    (e : EuclideanSpace Real (Fin n) ≃ᵃ[Real] EuclideanSpace Real (Fin n)) :
    euclideanRelativeInterior n (e '' C) = e '' euclideanRelativeInterior n C := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior, AffineEquiv.intrinsicInterior_image]

/-- A half-radius relative ball around a relative interior point is still in the relative
interior. -/
lemma small_ball_subset_relativeInterior (n : Nat)
    {C : Set (EuclideanSpace Real (Fin n))} {x : EuclideanSpace Real (Fin n)}
    (hx : x ∈ euclideanRelativeInterior n C) :
    ∃ ε : ℝ, 0 < ε ∧
      ((fun y => x + y) '' ((ε / 2) • euclideanUnitBall n)) ∩
          (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) ⊆
        euclideanRelativeInterior n C := by
  rcases hx with ⟨-, ε, hε, hxsub⟩
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rcases hy with ⟨hy_ball, hy_aff⟩
  have hε2 : 0 < ε / 2 := by linarith [hε]
  have hsubset :
      (fun v => y + v) '' ((ε / 2) • euclideanUnitBall n) ⊆
        (fun v => x + v) '' (ε • euclideanUnitBall n) :=
    translate_smul_unitBall_subset_translate_smul_unitBall (n := n) (x := x) (y := y)
      (ε := ε) hε hy_ball
  refine ⟨hy_aff, ε / 2, hε2, ?_⟩
  intro z hz
  rcases hz with ⟨hz_ball, hz_aff⟩
  have hz' : z ∈ (fun v => x + v) '' (ε • euclideanUnitBall n) :=
    hsubset hz_ball
  have hz'' :
      z ∈ ((fun v => x + v) '' (ε • euclideanUnitBall n)) ∩
          (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) :=
    ⟨hz', hz_aff⟩
  exact hxsub hz''

/-- Closure and relative interior are both idempotent for arbitrary subsets of Euclidean space. -/
theorem euclidean_closure_closure_eq_and_relativeInterior_relativeInterior_eq (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    closure (closure C) = closure C ∧
      euclideanRelativeInterior n (euclideanRelativeInterior n C) =
        euclideanRelativeInterior n C := by
  constructor
  · simp
  · apply subset_antisymm
    · exact (euclideanRelativeInterior_subset_closure n (euclideanRelativeInterior n C)).1
    · intro x hx
      have hx_aff :
          x ∈ (affineSpan Real (euclideanRelativeInterior n C) :
            Set (EuclideanSpace Real (Fin n))) :=
        subset_affineSpan (k := Real) (s := euclideanRelativeInterior n C) hx
      rcases small_ball_subset_relativeInterior (n := n) (C := C) (x := x) hx with
        ⟨ε, hε, hsubset⟩
      have hε2 : 0 < ε / 2 := by linarith [hε]
      have hri_subset : euclideanRelativeInterior n C ⊆ C :=
        (euclideanRelativeInterior_subset_closure n C).1
      have hspan :
          (affineSpan Real (euclideanRelativeInterior n C) :
            Set (EuclideanSpace Real (Fin n))) ⊆
            (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
        intro y hy
        exact (affineSpan_mono (k := Real) hri_subset) hy
      refine ⟨hx_aff, ε / 2, hε2, ?_⟩
      intro y hy
      rcases hy with ⟨hy_ball, hy_aff⟩
      have hy_affC :
          y ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) :=
        hspan hy_aff
      have hy' :
          y ∈ ((fun z => x + z) '' ((ε / 2) • euclideanUnitBall n)) ∩
              (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) :=
        ⟨hy_ball, hy_affC⟩
      exact hsubset hy'

/-- The relative interior of the coordinate direct sum is contained in the direct sum
of the relative interiors of its factors. -/
lemma euclideanRelativeInterior_directSumSetEuclidean_subset (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    euclideanRelativeInterior (m + p) (directSumSetEuclidean m p C1 C2) ⊆
      directSumSetEuclidean m p (euclideanRelativeInterior m C1)
        (euclideanRelativeInterior p C2) := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior, euclideanRelativeInterior_eq_intrinsicInterior,
    euclideanRelativeInterior_eq_intrinsicInterior]
  simp only [directSumSetEuclidean_eq_image_appendAffineEquiv, AffineEquiv.intrinsicInterior_image]
  change (appendAffineEquiv m p) '' intrinsicInterior ℝ (C1 ×ˢ C2) ⊆
    (appendAffineEquiv m p) '' (intrinsicInterior ℝ C1 ×ˢ intrinsicInterior ℝ C2)
  rw [intrinsicInterior_prod_eq]

/-- The direct sum of the relative interiors is contained in the relative interior of the
coordinate direct sum of arbitrary Euclidean sets. -/
lemma euclideanRelativeInterior_directSumSetEuclidean_superset (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    directSumSetEuclidean m p (euclideanRelativeInterior m C1)
        (euclideanRelativeInterior p C2) ⊆
      euclideanRelativeInterior (m + p) (directSumSetEuclidean m p C1 C2) := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior, euclideanRelativeInterior_eq_intrinsicInterior,
    euclideanRelativeInterior_eq_intrinsicInterior]
  simp only [directSumSetEuclidean_eq_image_appendAffineEquiv, AffineEquiv.intrinsicInterior_image]
  change (appendAffineEquiv m p) '' (intrinsicInterior ℝ C1 ×ˢ intrinsicInterior ℝ C2) ⊆
    (appendAffineEquiv m p) '' intrinsicInterior ℝ (C1 ×ˢ C2)
  rw [intrinsicInterior_prod_eq]

/-- Relative interior and closure commute with the coordinate direct sum of arbitrary
Euclidean sets: `ri (C1 ⊕ C2) = ri C1 ⊕ ri C2` and
`cl (C1 ⊕ C2) = cl C1 ⊕ cl C2`. -/
theorem euclideanRelativeInterior_directSumSetEuclidean_eq_and_closure_eq (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p)))
    :
    euclideanRelativeInterior (m + p) (directSumSetEuclidean m p C1 C2) =
        directSumSetEuclidean m p (euclideanRelativeInterior m C1)
          (euclideanRelativeInterior p C2) ∧
      closure (directSumSetEuclidean m p C1 C2) =
        directSumSetEuclidean m p (closure C1) (closure C2) := by
  constructor
  · apply subset_antisymm
    · exact euclideanRelativeInterior_directSumSetEuclidean_subset m p C1 C2
    · exact euclideanRelativeInterior_directSumSetEuclidean_superset m p C1 C2
  · exact closure_directSumSetEuclidean_eq m p C1 C2

/-- A point in the closure of a Euclidean set belongs to its affine span. -/
lemma mem_affineSpan_of_mem_closure {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    {y : EuclideanSpace Real (Fin n)} (hy : y ∈ closure C) :
    y ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
  have h := euclidean_closure_subset_closure_affineSpan n C
  rw [← h.2]
  exact h.1 hy

/-- The relative interior of a convex set is convex. -/
lemma convex_euclideanRelativeInterior (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (hC : Convex Real C) : Convex Real (euclideanRelativeInterior n C) := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior]
  exact hC.intrinsicInterior

/-- The affine span of the closure equals the affine span of the set. -/
lemma affineSpan_closure_eq (n : Nat) (C : Set (EuclideanSpace Real (Fin n))) :
    affineSpan Real (closure C) = affineSpan Real C := by
  rw [← intrinsicClosure_eq_closure (𝕜 := ℝ), affineSpan_intrinsicClosure]

/-- For any Euclidean subset, the relative interior defined by translated, positively scaled
closed unit balls intersected with the affine span is contained in the intrinsic interior. -/
lemma euclideanRelativeInterior_subset_intrinsicInterior (n : Nat)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanRelativeInterior n C ⊆ intrinsicInterior ℝ C := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior]

/-- The intrinsic interior is contained in the Euclidean relative interior. -/
lemma intrinsicInterior_subset_euclideanRelativeInterior (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    intrinsicInterior ℝ C ⊆ euclideanRelativeInterior n C := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior]

/-- The affine span of the intrinsic interior equals the affine span of a nonempty convex set. -/
lemma affineSpan_intrinsicInterior_eq (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    affineSpan Real (intrinsicInterior ℝ C) = affineSpan Real C := by
  exact hC.affineSpan_intrinsicInterior

/-- The closure and relative interior of a convex Euclidean set are convex and have the
same affine hull, hence the same dimension, as the set. If the set is nonempty, its
relative interior is nonempty. -/
theorem euclideanRelativeInterior_closure_convex_affineSpan (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) :
    Convex Real (closure C) ∧
      Convex Real (euclideanRelativeInterior n C) ∧
      affineSpan Real (closure C) = affineSpan Real C ∧
      affineSpan Real (euclideanRelativeInterior n C) = affineSpan Real C ∧
      (C.Nonempty → (euclideanRelativeInterior n C).Nonempty) := by
  refine ⟨hC.closure, convex_euclideanRelativeInterior n C hC, affineSpan_closure_eq n C, ?_, ?_⟩
  · rw [euclideanRelativeInterior_eq_intrinsicInterior]
    exact hC.affineSpan_intrinsicInterior
  · rw [euclideanRelativeInterior_eq_intrinsicInterior]
    exact Set.Nonempty.intrinsicInterior hC

/-- For a nonempty convex set, `cl C` is contained in `cl (ri C)`. -/
lemma euclidean_closure_subset_closure_relativeInterior_of_nonempty (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    closure C ⊆ closure (euclideanRelativeInterior n C) := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior, hC.closure_intrinsicInterior]

/-- The relative interior is monotone with respect to closure. -/
lemma euclideanRelativeInterior_subset_relativeInterior_closure (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) :
    euclideanRelativeInterior n C ⊆ euclideanRelativeInterior n (closure C) := by
  simpa only [euclideanRelativeInterior_eq_intrinsicInterior] using
    (intrinsicInterior_subset_intrinsicInterior_closure (C := C))

/-- For a nonempty convex set, `ri (cl C)` is contained in `ri C`. -/
lemma euclideanRelativeInterior_closure_subset (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    euclideanRelativeInterior n (closure C) ⊆ euclideanRelativeInterior n C := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior, hC.intrinsicInterior_closure]
  exact Set.Subset.rfl

/-- For any convex set `C` in `R^n`,
`cl (ri C) = cl C` and `ri (cl C) = ri C`. -/
theorem euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) :
    closure (euclideanRelativeInterior n C) = closure C ∧
      euclideanRelativeInterior n (closure C) = euclideanRelativeInterior n C := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior]
  exact ⟨hC.closure_intrinsicInterior, hC.intrinsicInterior_closure⟩

/-- Closure equality for convex sets yields equality of relative interiors. -/
lemma euclideanRelativeInterior_eq_of_closure_eq (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) :
    closure C1 = closure C2 →
      euclideanRelativeInterior n C1 = euclideanRelativeInterior n C2 := by
  intro hcl
  have hri1 :
      euclideanRelativeInterior n (closure C1) = euclideanRelativeInterior n C1 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C1 hC1).2
  have hri2 :
      euclideanRelativeInterior n (closure C2) = euclideanRelativeInterior n C2 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C2 hC2).2
  calc
    euclideanRelativeInterior n C1
        = euclideanRelativeInterior n (closure C1) := by
          simpa using hri1.symm
    _ = euclideanRelativeInterior n (closure C2) := by simp [hcl]
    _ = euclideanRelativeInterior n C2 := hri2

/-- Relative interior equality for convex sets yields equality of closures. -/
lemma euclidean_closure_eq_of_relativeInterior_eq (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) :
    euclideanRelativeInterior n C1 = euclideanRelativeInterior n C2 →
      closure C1 = closure C2 := by
  intro hri
  have hcl1 : closure (euclideanRelativeInterior n C1) = closure C1 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C1 hC1).1
  have hcl2 : closure (euclideanRelativeInterior n C2) = closure C2 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C2 hC2).1
  calc
    closure C1 = closure (euclideanRelativeInterior n C1) := by
      simpa using hcl1.symm
    _ = closure (euclideanRelativeInterior n C2) := by simp [hri]
    _ = closure C2 := hcl2

/-- Closure equality yields a relative interior and closure sandwich. -/
lemma euclidean_between_of_closure_eq (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) :
    closure C1 = closure C2 →
      (euclideanRelativeInterior n C1 ⊆ C2 ∧ C2 ⊆ closure C1) := by
  intro hcl
  have hri_eq :
      euclideanRelativeInterior n C1 = euclideanRelativeInterior n C2 :=
    euclideanRelativeInterior_eq_of_closure_eq n C1 C2 hC1 hC2 hcl
  have hri_sub : euclideanRelativeInterior n C2 ⊆ C2 :=
    (euclideanRelativeInterior_subset_closure n C2).1
  have hC2_sub : C2 ⊆ closure C2 :=
    (euclideanRelativeInterior_subset_closure n C2).2
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ euclideanRelativeInterior n C2 := by
      simpa [hri_eq] using hx
    exact hri_sub hx'
  · intro x hx
    have hx' : x ∈ closure C2 := hC2_sub hx
    simpa [hcl] using hx'

/-- A relative interior and closure sandwich yields equality of closures. -/
lemma euclidean_closure_eq_of_between (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1) :
    (euclideanRelativeInterior n C1 ⊆ C2 ∧ C2 ⊆ closure C1) →
      closure C1 = closure C2 := by
  intro hbetween
  rcases hbetween with ⟨hri_sub, hC2_sub⟩
  have hcl1 : closure (euclideanRelativeInterior n C1) = closure C1 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C1 hC1).1
  have hcl_le : closure C1 ⊆ closure C2 := by
    have hri_cl : closure (euclideanRelativeInterior n C1) ⊆ closure C2 :=
      closure_mono hri_sub
    simpa [hcl1] using hri_cl
  have hcl_ge : closure C2 ⊆ closure C1 := by
    have hcl : closure C2 ⊆ closure (closure C1) :=
      closure_mono hC2_sub
    simpa [closure_closure] using hcl
  exact le_antisymm hcl_le hcl_ge

/-- Let `C1` and `C2` be convex sets in `R^n`. Then
`cl C1 = cl C2` if and only if `ri C1 = ri C2`. These conditions are equivalent to
`ri C1 ⊆ C2 ⊆ cl C1`. -/
theorem euclidean_closure_eq_iff_relativeInterior_eq_and_between (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) :
    (closure C1 = closure C2 ↔ euclideanRelativeInterior n C1 = euclideanRelativeInterior n C2) ∧
      (closure C1 = closure C2 ↔
        (euclideanRelativeInterior n C1 ⊆ C2 ∧ C2 ⊆ closure C1)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact euclideanRelativeInterior_eq_of_closure_eq n C1 C2 hC1 hC2
    · exact euclidean_closure_eq_of_relativeInterior_eq n C1 C2 hC1 hC2
  · refine ⟨?_, ?_⟩
    · exact euclidean_between_of_closure_eq n C1 C2 hC1 hC2
    · exact euclidean_closure_eq_of_between n C1 C2 hC1

/-- If `C` is a convex set in `R^n`, then every open set which meets `cl C`
also meets `ri C`. -/
theorem euclidean_open_meets_closure_meets_relativeInterior (n : Nat)
    (C U : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (hU : IsOpen U) :
    (U ∩ closure C).Nonempty → (U ∩ euclideanRelativeInterior n C).Nonempty := by
  intro hmeet
  rcases hmeet with ⟨x, hxU, hxcl⟩
  have hcl : closure (euclideanRelativeInterior n C) = closure C :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C hC).1
  have hmeet' : (closure (euclideanRelativeInterior n C) ∩ U).Nonempty := by
    have hxcl' : x ∈ closure (euclideanRelativeInterior n C) := by
      simpa [hcl] using hxcl
    exact ⟨x, hxcl', hxU⟩
  have hmeet'' : (euclideanRelativeInterior n C ∩ U).Nonempty :=
    (closure_inter_open_nonempty_iff (s := euclideanRelativeInterior n C) (t := U) hU).1 hmeet'
  rcases hmeet'' with ⟨y, hyri, hyU⟩
  exact ⟨y, hyU, hyri⟩

/-- A subset of the relative boundary has affine span contained in the ambient affine span. -/
lemma affineSpan_le_of_subset_euclideanRelativeBoundary (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n)))
    (hC1sub : C1 ⊆ euclideanRelativeBoundary n C2) :
    affineSpan Real C1 ≤ affineSpan Real C2 := by
  have hsubset : C1 ⊆ closure C2 := by
    intro x hx
    exact (hC1sub hx).1
  have hspan : affineSpan Real C1 ≤ affineSpan Real (closure C2) :=
    affineSpan_mono Real hsubset
  simpa [affineSpan_closure_eq n C2] using hspan

/-- If `C1` is a non-empty convex subset of the relative boundary of a
non-empty convex set `C2` in `R^n`, then `dim C1 < dim C2`. -/
theorem euclidean_dim_lt_of_convex_subset_relativeBoundary (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) (hC1ne : C1.Nonempty) (hC2ne : C2.Nonempty)
    (hC1sub : C1 ⊆ euclideanRelativeBoundary n C2) :
    Module.finrank Real (affineSpan Real C1).direction <
      Module.finrank Real (affineSpan Real C2).direction := by
  have hspan := affineSpan_le_of_subset_euclideanRelativeBoundary n C1 C2 hC1sub
  have hle := Submodule.finrank_mono (AffineSubspace.direction_le hspan)
  by_contra hnotlt
  have heq := AffineSubspace.eq_of_le_of_finrank_direction_eq (hC1ne.affineSpan (k := ℝ))
    hspan (le_antisymm hle (le_of_not_gt hnotlt))
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hC1 hC1ne
  have hxC1 := intrinsicInterior_subset hx
  have hdisj : Disjoint C1 (intrinsicInterior ℝ C2) := by
    refine Set.disjoint_left.2 fun y hy hyri ↦ (hC1sub hy).2 ?_
    simpa only [euclideanRelativeInterior_eq_intrinsicInterior] using hyri
  have hxcl : x ∈ closure (intrinsicInterior ℝ C2) := by
    rw [hC2.closure_intrinsicInterior]
    exact (hC1sub hxC1).1
  exact not_mem_closure_intrinsicInterior_of_disjoint hx heq hdisj hxcl

/-- A relative interior point allows extending any segment past it inside `C`. -/
lemma euclideanRelativeInterior_exists_lineMap_mem (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) {z : EuclideanSpace Real (Fin n)}
    (hz : z ∈ euclideanRelativeInterior n C) :
    ∀ x ∈ C, ∃ μ > (1 : Real), (1 - μ) • x + μ • z ∈ C := by
  rw [euclideanRelativeInterior_eq_intrinsicInterior] at hz
  intro x hx
  simpa only [AffineMap.lineMap_apply_module] using exists_lineMap_mem_of_mem_intrinsicInterior hz hx

/-- Let `C` be a non-empty convex set in `R^n`. Then `z ∈ ri C` if and only if,
for every `x ∈ C`, there exists `μ > 1` such that `(1 - μ) x + μ z` belongs to `C`. -/
theorem euclideanRelativeInterior_iff_forall_exists_affine_combination_mem (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty)
    (z : EuclideanSpace Real (Fin n)) :
    z ∈ euclideanRelativeInterior n C ↔
      ∀ x ∈ C, ∃ μ > (1 : Real), (1 - μ) • x + μ • z ∈ C := by
  simpa only [euclideanRelativeInterior_eq_intrinsicInterior, AffineMap.lineMap_apply_module] using
    (hC.mem_intrinsicInterior_iff_forall_exists_lineMap_mem (x := z) hCne)

/-- Let `C` be a convex set in `R^n`. Then `z ∈ int C` if and only if, for
every `y ∈ R^n`, there exists `ε > 0` such that `z + ε y ∈ C`. -/
theorem euclidean_interior_iff_forall_exists_add_smul_mem (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (z : EuclideanSpace Real (Fin n)) :
    z ∈ interior C ↔
      ∀ y : EuclideanSpace Real (Fin n), ∃ ε > (0 : Real), z + ε • y ∈ C := by
  exact hC.mem_interior_iff_forall_exists_pos_add_smul_mem

/-- Points in all closures lie in the closure of the intersection of relative interiors. -/
lemma iInter_closure_subset_closure_iInter_relativeInterior (n : Nat) {I : Type*}
    (C : I → Set (EuclideanSpace Real (Fin n))) (hC : ∀ i, Convex Real (C i))
    (hri : (⋂ i, euclideanRelativeInterior n (C i)).Nonempty) :
    (⋂ i, closure (C i)) ⊆ closure (⋂ i, euclideanRelativeInterior n (C i)) := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior] at hri ⊢
  exact iInter_closure_subset_closure_iInter_intrinsicInterior C hC hri

/-- A uniform extension parameter exists in a finite intersection of convex sets. -/
lemma exists_lineMap_mem_iInter_of_finite (n : Nat) {I : Type*} [Finite I]
    (C : I → Set (EuclideanSpace Real (Fin n))) (hC : ∀ i, Convex Real (C i))
    {x z : EuclideanSpace Real (Fin n)}
    (hz : z ∈ ⋂ i, euclideanRelativeInterior n (C i)) (hx : x ∈ ⋂ i, C i) :
    ∃ μ > (1 : Real), (1 - μ) • x + μ • z ∈ ⋂ i, C i := by
  rw [show (⋂ i, euclideanRelativeInterior n (C i)) = ⋂ i, intrinsicInterior ℝ (C i) by
    simp only [euclideanRelativeInterior_eq_intrinsicInterior]] at hz
  simpa only [AffineMap.lineMap_apply_module] using
    exists_lineMap_mem_iInter_of_mem_intrinsicInterior C hC hx hz

/-- Closure commutes with arbitrary intersections of convex Euclidean sets whose relative
interiors have a common point. -/
theorem euclidean_closure_iInter_eq_iInter_closure_of_common_relativeInterior (n : Nat)
    {I : Type*} (C : I → Set (EuclideanSpace Real (Fin n))) (hC : ∀ i, Convex Real (C i))
    (hri : (⋂ i, euclideanRelativeInterior n (C i)).Nonempty) :
    closure (⋂ i, C i) = ⋂ i, closure (C i) := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior] at hri
  exact closure_iInter_eq_iInter_closure_of_common_intrinsicInterior C hC hri

/-- Relative interior commutes with finite intersections of convex Euclidean sets whose relative
interiors have a common point. -/
theorem euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite (n : Nat)
    {I : Type*} [Finite I] (C : I → Set (EuclideanSpace Real (Fin n)))
    (hC : ∀ i, Convex Real (C i))
    (hri : (⋂ i, euclideanRelativeInterior n (C i)).Nonempty) :
    euclideanRelativeInterior n (⋂ i, C i) = ⋂ i, euclideanRelativeInterior n (C i) := by
  simp only [euclideanRelativeInterior_eq_intrinsicInterior] at hri ⊢
  exact intrinsicInterior_iInter_eq_iInter_intrinsicInterior_of_finite C hC hri

/-- Let `C` be convex and let `M` be an affine set containing a point of
`ri C`. Then `ri (M ∩ C) = M ∩ ri C` and `cl (M ∩ C) = M ∩ cl C`. -/
theorem euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (M : AffineSubspace Real (EuclideanSpace Real (Fin n)))
    (hM : ((M : Set (EuclideanSpace Real (Fin n))) ∩ euclideanRelativeInterior n C).Nonempty) :
    euclideanRelativeInterior n ((M : Set (EuclideanSpace Real (Fin n))) ∩ C) =
        (M : Set (EuclideanSpace Real (Fin n))) ∩ euclideanRelativeInterior n C ∧
      closure ((M : Set (EuclideanSpace Real (Fin n))) ∩ C) =
        (M : Set (EuclideanSpace Real (Fin n))) ∩ closure C := by
  let D : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    if i = 0 then (M : Set (EuclideanSpace ℝ (Fin n))) else C
  have hD0 : D 0 = (M : Set (EuclideanSpace ℝ (Fin n))) := by simp [D]
  have hD1 : D 1 = C := by simp [D]
  have hconv : ∀ i, Convex ℝ (D i) :=
    Fin.forall_fin_two.2 ⟨hD0.symm ▸ M.convex, hD1.symm ▸ hC⟩
  have hri : (⋂ i, euclideanRelativeInterior n (D i)).Nonempty := by
    rw [iInter_fin_two_eq_inter, hD0, hD1, euclideanRelativeInterior_affineSubspace_eq]
    exact hM
  constructor
  · simpa only [iInter_fin_two_eq_inter, hD0, hD1, euclideanRelativeInterior_affineSubspace_eq]
      using euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite n D hconv hri
  · simpa only [iInter_fin_two_eq_inter, hD0, hD1, (affineSubspace_isClosed n M).closure_eq]
      using euclidean_closure_iInter_eq_iInter_closure_of_common_relativeInterior n D hconv hri

/-- A relative interior point has a positive-radius ball whose intersection with the affine span
lies in the relative interior. -/
lemma euclideanRelativeInterior_ball_subset (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) {x : EuclideanSpace Real (Fin n)}
    (hx : x ∈ euclideanRelativeInterior n C) :
    ∃ ε : ℝ, 0 < ε ∧
      ((fun y => x + y) '' (ε • euclideanUnitBall n)) ∩
        (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) ⊆
        euclideanRelativeInterior n C := by
  obtain ⟨ε, hε, hball⟩ := small_ball_subset_relativeInterior n hx
  exact ⟨ε / 2, half_pos hε, hball⟩

/-- If a convex set lies in the closure of another set and meets the complement of its relative
boundary, their relative interiors intersect. -/
lemma relativeInterior_inter_nonempty_of_not_subset_relativeBoundary (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n)))
    (hC2 : Convex Real C2) (hC2sub : C2 ⊆ closure C1)
    (hC2not : ¬ C2 ⊆ euclideanRelativeBoundary n C1) :
    (euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n C1).Nonempty := by
  classical
  rcases Set.not_subset.mp hC2not with ⟨x, hxC2, hxnot⟩
  have hxclC1 : x ∈ closure C1 := hC2sub hxC2
  have hxriC1 : x ∈ euclideanRelativeInterior n C1 := by
    by_contra hxri
    exact hxnot ⟨hxclC1, hxri⟩
  obtain ⟨ε, hε, hball⟩ :=
    euclideanRelativeInterior_ball_subset n C1 (x := x) hxriC1
  have hcl_eq :
      closure (euclideanRelativeInterior n C2) = closure C2 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C2 hC2).1
  have hxclri : x ∈ closure (euclideanRelativeInterior n C2) := by
    have hxclC2 : x ∈ closure C2 := subset_closure hxC2
    simpa [hcl_eq] using hxclC2
  rcases (Metric.mem_closure_iff.mp hxclri) (ε / 2) (by linarith [hε]) with
    ⟨y, hyri, hydist⟩
  have hyC2 : y ∈ C2 := (euclideanRelativeInterior_subset_closure n C2).1 hyri
  have hyclC1 : y ∈ closure C1 := hC2sub hyC2
  have hy_aff :
      y ∈ (affineSpan Real C1 : Set (EuclideanSpace Real (Fin n))) :=
    mem_affineSpan_of_mem_closure (n := n) (C := C1) hyclC1
  have hnorm : ‖y - x‖ ≤ ε := by
    have hdist' : ‖y - x‖ < ε / 2 := by
      have hdist' : dist y x < ε / 2 := by
        simpa [dist_comm] using hydist
      simpa [dist_eq_norm] using hdist'
    linarith [hdist']
  have hy_ball :
      y ∈ (fun z => x + z) '' (ε • euclideanUnitBall n) := by
    refine ⟨y - x, ?_, by simp⟩
    exact mem_smul_unitBall_of_norm_le (n := n) (ε := ε) hε hnorm
  have hyriC1 : y ∈ euclideanRelativeInterior n C1 := hball ⟨hy_ball, hy_aff⟩
  exact ⟨y, ⟨hyri, hyriC1⟩⟩

/-- If the relative interiors of a convex set and the closure of another convex set meet, their
intersection has relative interior equal to the intersection of their relative interiors. -/
lemma euclideanRelativeInterior_inter_closure_eq (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2)
    (hri :
      (euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1)).Nonempty) :
    euclideanRelativeInterior n (C2 ∩ closure C1) =
      euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1) := by
  classical
  let D : Fin 2 → Set (EuclideanSpace Real (Fin n)) := fun i =>
    if i = 0 then C2 else closure C1
  have hD0 : D 0 = C2 := by simp [D]
  have hD1 : D 1 = closure C1 := by simp [D]
  have hconv : ∀ i, Convex Real (D i) :=
    Fin.forall_fin_two.2 ⟨hD0.symm ▸ hC2, hD1.symm ▸ hC1.closure⟩
  have hri' : (⋂ i, euclideanRelativeInterior n (D i)).Nonempty := by
    simpa only [iInter_fin_two_eq_inter, hD0, hD1] using hri
  simpa only [iInter_fin_two_eq_inter, hD0, hD1] using
    euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite n D hconv hri'

/-- If a convex set lies in the closure of another convex set and is not contained in its relative
boundary, its relative interior lies in the relative interior of the latter set. -/
theorem relativeInterior_subset_of_subset_closure_not_subset_relativeBoundary (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) (hC2sub : C2 ⊆ closure C1)
    (hC2not : ¬ C2 ⊆ euclideanRelativeBoundary n C1) :
    euclideanRelativeInterior n C2 ⊆ euclideanRelativeInterior n C1 := by
  classical
  have hri_nonempty :
      (euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n C1).Nonempty :=
    relativeInterior_inter_nonempty_of_not_subset_relativeBoundary n C1 C2 hC2 hC2sub hC2not
  have hri_closure_eq :
      euclideanRelativeInterior n (closure C1) = euclideanRelativeInterior n C1 :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C1 hC1).2
  have hri_nonempty' :
      (euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1)).Nonempty := by
    simpa [hri_closure_eq] using hri_nonempty
  have hri_eq :
      euclideanRelativeInterior n (C2 ∩ closure C1) =
        euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1) :=
    euclideanRelativeInterior_inter_closure_eq n C1 C2 hC1 hC2 hri_nonempty'
  have hInter : C2 ∩ closure C1 = C2 := by
    ext x; constructor
    · intro hx; exact hx.1
    · intro hx; exact ⟨hx, hC2sub hx⟩
  have hri_eq' :
      euclideanRelativeInterior n C2 =
        euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1) := by
    simpa [hInter] using hri_eq
  intro x hx
  have hx' :
      x ∈ euclideanRelativeInterior n C2 ∩ euclideanRelativeInterior n (closure C1) := by
    exact (Eq.mp (congrArg (fun s => x ∈ s) hri_eq') hx)
  have hxC1 : x ∈ euclideanRelativeInterior n C1 := by
    simpa [hri_closure_eq] using hx'.2
  exact hxC1

/-- Linear maps send closures into the closure of the image. -/
lemma image_closure_subset_closure_image_linearMap (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n)))
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    A '' closure C ⊆ closure (A '' C) := by
  simpa using
    (image_closure_subset_closure_image (f := A) (s := C) A.continuous_of_finiteDimensional)

/-- A linear map sends relative interior points of a convex set into the relative interior of its
image. -/
lemma image_relativeInterior_subset_relativeInterior_image (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    A '' euclideanRelativeInterior n C ⊆ euclideanRelativeInterior m (A '' C) := by
  rintro z ⟨z', hz', rfl⟩
  have hzC : z' ∈ C := (euclideanRelativeInterior_subset_closure n C).1 hz'
  have hCne : C.Nonempty := ⟨z', hzC⟩
  have hconv : Convex Real (A '' C) := hC.linear_image A
  have hne : (A '' C).Nonempty := ⟨A z', ⟨z', hzC, rfl⟩⟩
  have hz_prop :
      ∀ x ∈ C, ∃ μ > (1 : Real), (1 - μ) • x + μ • z' ∈ C :=
    (euclideanRelativeInterior_iff_forall_exists_affine_combination_mem n C hC hCne z').1 hz'
  refine
    (euclideanRelativeInterior_iff_forall_exists_affine_combination_mem m (A '' C) hconv hne
        (A z')).2 ?_
  intro x hx
  rcases hx with ⟨x', hx', rfl⟩
  rcases hz_prop x' hx' with ⟨μ, hμ, hmem⟩
  refine ⟨μ, hμ, ?_⟩
  refine ⟨(1 - μ) • x' + μ • z', hmem, ?_⟩
  simp [map_add, map_smul]

/-- Linear images of a convex set and its relative interior have the same closure. -/
lemma closure_image_eq_closure_image_relativeInterior (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    closure (A '' C) = closure (A '' euclideanRelativeInterior n C) := by
  have hcl_eq :
      closure (euclideanRelativeInterior n C) = closure C :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C hC).1
  have hsubset1 :
      closure (A '' euclideanRelativeInterior n C) ⊆ closure (A '' C) :=
    closure_mono (Set.image_mono (euclideanRelativeInterior_subset_closure n C).1)
  have hsubset2 :
      closure (A '' C) ⊆ closure (A '' euclideanRelativeInterior n C) := by
    have himage_closure :
        A '' closure (euclideanRelativeInterior n C) ⊆
          closure (A '' euclideanRelativeInterior n C) :=
      image_closure_subset_closure_image_linearMap n m (euclideanRelativeInterior n C) A
    have hsubset : A '' C ⊆ closure (A '' euclideanRelativeInterior n C) := by
      intro x hx
      rcases hx with ⟨y, hyC, rfl⟩
      have hycl : y ∈ closure (euclideanRelativeInterior n C) := by
        have hycl' : y ∈ closure C := subset_closure hyC
        simpa [hcl_eq] using hycl'
      have : A y ∈ A '' closure (euclideanRelativeInterior n C) := ⟨y, hycl, rfl⟩
      exact himage_closure this
    simpa [closure_closure] using (closure_mono hsubset)
  exact le_antisymm hsubset2 hsubset1

/-- The relative interior of a linear image of a convex set lies in the image of its relative
interior. -/
lemma relativeInterior_image_subset_image_relativeInterior (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    euclideanRelativeInterior m (A '' C) ⊆ A '' euclideanRelativeInterior n C := by
  have hconv1 : Convex Real (A '' C) := hC.linear_image A
  have hconv2 : Convex Real (A '' euclideanRelativeInterior n C) :=
    (convex_euclideanRelativeInterior n C hC).linear_image A
  have hcl_eq :
      closure (A '' C) = closure (A '' euclideanRelativeInterior n C) :=
    closure_image_eq_closure_image_relativeInterior n m C hC A
  have hbetween' :=
    ((euclidean_closure_eq_iff_relativeInterior_eq_and_between m (A '' C)
        (A '' euclideanRelativeInterior n C) hconv1 hconv2).2).mp hcl_eq
  exact hbetween'.1

/-- For a convex set, relative interior commutes with linear images, and the image of the closure
lies in the closure of the image. -/
theorem euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m)) :
    euclideanRelativeInterior m (A '' C) = A '' euclideanRelativeInterior n C ∧
      A '' closure C ⊆ closure (A '' C) := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · exact relativeInterior_image_subset_image_relativeInterior n m C hC A
    · exact image_relativeInterior_subset_relativeInterior_image n m C hC A
  · exact image_closure_subset_closure_image_linearMap n m C A

/-- Relative interior commutes with pointwise multiplication of a convex set by any real scalar.
-/
theorem euclideanRelativeInterior_smul (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (hC : Convex Real C) (r : Real) :
    euclideanRelativeInterior n (r • C) = r • euclideanRelativeInterior n C := by
  exact (euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset n n C hC
    (LinearMap.lsmul Real (EuclideanSpace Real (Fin n)) r)).1

/-- The coordinate direct sum of two convex sets is convex for any two block dimensions. -/
lemma convex_directSumSetEuclidean_of_convex (n m : Nat)
    (C1 : Set (EuclideanSpace Real (Fin n))) (C2 : Set (EuclideanSpace Real (Fin m)))
    (hC1 : Convex Real C1) (hC2 : Convex Real C2) :
    Convex Real (directSumSetEuclidean n m C1 C2) := by
  have hprod : Convex Real (Set.prod C1 C2) :=
    Convex.prod hC1 hC2
  simpa [directSumSetEuclidean_eq_image_appendAffineEquiv] using
    (Convex.affine_image (f := (appendAffineEquiv n m).toAffineMap) hprod)

/-- The relative interior of a Minkowski sum of convex sets is the sum of their relative
interiors, and its closure contains the sum of their closures. -/
theorem euclideanRelativeInterior_add_eq_and_closure_add_superset (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) (hC1 : Convex Real C1)
    (hC2 : Convex Real C2) :
    euclideanRelativeInterior n (C1 + C2) =
        euclideanRelativeInterior n C1 + euclideanRelativeInterior n C2 ∧
      closure C1 + closure C2 ⊆ closure (C1 + C2) := by
  classical
  let D : Set (EuclideanSpace Real (Fin (n + n))) := directSumSetEuclidean n n C1 C2
  let A : EuclideanSpace Real (Fin (n + n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
    ((LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin n))) +
        (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin n)))).comp
      (appendAffineEquiv n n).symm.linear.toLinearMap
  have hconv : Convex Real D := by
    simpa [D] using (convex_directSumSetEuclidean_of_convex n n C1 C2 hC1 hC2)
  have hlin :=
    euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset
      (n := n + n) (m := n) (C := D) hconv A
  have hdirect :=
    euclideanRelativeInterior_directSumSetEuclidean_eq_and_closure_eq n n C1 C2
  have himage : A '' D = C1 + C2 := by
    simpa [A, D] using
      (image_directSumSet_add (n := n) (C1 := C1) (C2 := C2))
  have himage_ri :
      A '' euclideanRelativeInterior (n + n) D =
        euclideanRelativeInterior n C1 + euclideanRelativeInterior n C2 := by
    have htmp :
        A '' directSumSetEuclidean n n (euclideanRelativeInterior n C1)
            (euclideanRelativeInterior n C2) =
          euclideanRelativeInterior n C1 + euclideanRelativeInterior n C2 := by
      simpa [A] using
        (image_directSumSet_add (n := n)
          (C1 := euclideanRelativeInterior n C1)
          (C2 := euclideanRelativeInterior n C2))
    simpa [D, hdirect.1] using htmp
  have himage_closure : A '' closure D = closure C1 + closure C2 := by
    have htmp :
        A '' directSumSetEuclidean n n (closure C1) (closure C2) =
          closure C1 + closure C2 := by
      simpa [A] using
        (image_directSumSet_add (n := n) (C1 := closure C1) (C2 := closure C2))
    simpa [D, hdirect.2] using htmp
  refine ⟨?_, ?_⟩
  · simpa [himage, himage_ri] using hlin.1
  · simpa [himage, himage_closure] using hlin.2

/-- Relative interior and closure of a coordinate cylinder with unrestricted first block
are obtained by taking relative interior and closure of its second factor. -/
lemma euclideanRelativeInterior_closure_directSum_univ (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin m))) :
    let D := directSumSetEuclidean n m Set.univ C
    euclideanRelativeInterior (n + m) D =
        directSumSetEuclidean n m Set.univ (euclideanRelativeInterior m C) ∧
      closure D = directSumSetEuclidean n m Set.univ (closure C) := by
  classical
  intro D
  have h :=
    euclideanRelativeInterior_directSumSetEuclidean_eq_and_closure_eq
      (m := n) (p := m)
      (C1 := (Set.univ : Set (EuclideanSpace Real (Fin n)))) (C2 := C)
  have hri_univ :
      euclideanRelativeInterior n (Set.univ : Set (EuclideanSpace Real (Fin n))) = Set.univ := by
    simpa using
      (euclideanRelativeInterior_affineSubspace_eq n
        (⊤ : AffineSubspace Real (EuclideanSpace Real (Fin n))))
  refine ⟨?_, ?_⟩
  · simpa [D, hri_univ] using h.1
  · simpa [D] using h.2

/-- If the preimage of the relative interior of a convex set under a linear map is nonempty,
both relative interior and closure commute with preimage under that map. -/
theorem euclideanRelativeInterior_preimage_linearMap_eq_and_closure_preimage (n m : Nat)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (C : Set (EuclideanSpace Real (Fin m))) (hC : Convex Real C)
    (hri : (A ⁻¹' euclideanRelativeInterior m C).Nonempty) :
    euclideanRelativeInterior n (A ⁻¹' C) = A ⁻¹' euclideanRelativeInterior m C ∧
      closure (A ⁻¹' C) = A ⁻¹' closure C := by
  classical
  let e := appendAffineEquiv n m
  let P : EuclideanSpace Real (Fin (n + m)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
    (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
        (M₂ := EuclideanSpace Real (Fin m))).comp e.symm.linear.toLinearMap
  let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + m))) :=
    (A.graph).toAffineSubspace.map e.toAffineMap
  let D : Set (EuclideanSpace Real (Fin (n + m))) :=
    directSumSetEuclidean n m Set.univ C
  have hconvD : Convex Real D := by
    simpa [D] using
      (convex_directSumSetEuclidean_of_convex n m Set.univ C convex_univ hC)
  have hDri :
      euclideanRelativeInterior (n + m) D =
        directSumSetEuclidean n m Set.univ (euclideanRelativeInterior m C) :=
    (euclideanRelativeInterior_closure_directSum_univ n m C).1
  have hpre_ri :
      P '' ((M : Set _) ∩ directSumSetEuclidean n m Set.univ
        (euclideanRelativeInterior m C)) = A ⁻¹' euclideanRelativeInterior m C := by
    simpa [P, M] using
      (preimage_eq_proj_graph_inter_directSum (n := n) (m := m) (A := A)
        (S := euclideanRelativeInterior m C))
  have hM_nonempty :
      ((M : Set _) ∩ euclideanRelativeInterior (n + m) D).Nonempty := by
    rw [hDri]
    apply (Set.image_nonempty (f := P)).mp
    rwa [hpre_ri]
  have hMD :=
    euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq
      (n := n + m) (C := D) hconvD M hM_nonempty
  have hconvM : Convex Real (M : Set (EuclideanSpace Real (Fin (n + m)))) := by
    simpa using (AffineSubspace.convex (Q := M))
  have hconvMD : Convex Real ((M : Set _) ∩ D) := hconvM.inter hconvD
  have hlin :=
    euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset
      (n := n + m) (m := n) (C := (M : Set _) ∩ D) hconvMD P
  have hDcl :
      closure D = directSumSetEuclidean n m Set.univ (closure C) :=
    (euclideanRelativeInterior_closure_directSum_univ n m C).2
  have hpre :
      P '' ((M : Set _) ∩ D) = A ⁻¹' C := by
    simpa [P, M, D] using
      (preimage_eq_proj_graph_inter_directSum (n := n) (m := m) (A := A) (S := C))
  have hpre_cl :
      P '' ((M : Set _) ∩ directSumSetEuclidean n m Set.univ (closure C)) =
        A ⁻¹' closure C := by
    simpa [P, M] using
      (preimage_eq_proj_graph_inter_directSum (n := n) (m := m) (A := A) (S := closure C))
  have hri_eq :
      euclideanRelativeInterior n (A ⁻¹' C) = A ⁻¹' euclideanRelativeInterior m C := by
    calc
      euclideanRelativeInterior n (A ⁻¹' C) =
          P '' ((M : Set _) ∩ euclideanRelativeInterior (n + m) D) := by
            calc
              euclideanRelativeInterior n (A ⁻¹' C) =
                  euclideanRelativeInterior n (P '' ((M : Set _) ∩ D)) := by
                    simp [hpre]
              _ = P '' euclideanRelativeInterior (n + m) ((M : Set _) ∩ D) := hlin.1
              _ = P '' ((M : Set _) ∩ euclideanRelativeInterior (n + m) D) := by
                  simp [hMD.1]
      _ = P '' ((M : Set _) ∩ directSumSetEuclidean n m Set.univ
            (euclideanRelativeInterior m C)) := by
            simp [hDri]
      _ = A ⁻¹' euclideanRelativeInterior m C := hpre_ri
  have hcl_superset : A ⁻¹' closure C ⊆ closure (A ⁻¹' C) := by
    have h2 :
        P '' ((M : Set _) ∩ directSumSetEuclidean n m Set.univ (closure C)) ⊆
          closure (A ⁻¹' C) := by
      simpa [hpre, hMD.2, hDcl] using hlin.2
    simpa [hpre_cl] using h2
  have hcl_subset : closure (A ⁻¹' C) ⊆ A ⁻¹' closure C :=
    (A.continuous_of_finiteDimensional).closure_preimage_subset C
  refine ⟨hri_eq, ?_⟩
  exact subset_antisymm hcl_subset hcl_superset

/-- Relative interior of a section `{y} ⊕ C_y` is the image of `ri C_y`. -/
lemma euclideanRelativeInterior_section_image (m p : Nat)
    (C : Set (EuclideanSpace Real (Fin (m + p)))) (hC : Convex Real C)
    (y : EuclideanSpace Real (Fin m)) :
    let e := appendAffineEquiv m p
    let Cy : EuclideanSpace Real (Fin m) → Set (EuclideanSpace Real (Fin p)) :=
      fun y => {z | e (y, z) ∈ C}
    euclideanRelativeInterior (m + p) (directSumSetEuclidean m p ({y}) (Cy y)) =
      (fun z => e (y, z)) '' euclideanRelativeInterior p (Cy y) := by
  classical
  intro e Cy
  have hconv_Cy : Convex Real (Cy y) := by
    let f1 : EuclideanSpace Real (Fin p) →ᵃ[Real] EuclideanSpace Real (Fin m) :=
      AffineMap.const (k := Real) (P1 := EuclideanSpace Real (Fin p)) y
    let f2 : EuclideanSpace Real (Fin p) →ᵃ[Real] EuclideanSpace Real (Fin p) :=
      AffineMap.id (k := Real) (V1 := EuclideanSpace Real (Fin p))
        (P1 := EuclideanSpace Real (Fin p))
    let f : EuclideanSpace Real (Fin p) →ᵃ[Real]
        (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin p)) :=
      AffineMap.prod f1 f2
    let g : EuclideanSpace Real (Fin p) →ᵃ[Real] EuclideanSpace Real (Fin (m + p)) :=
      (appendAffineEquiv m p).toAffineMap.comp f
    have hpre : Cy y = g ⁻¹' C := by
      ext z
      simp [Cy, g, f, f1, f2, e]
    have : Convex Real (g ⁻¹' C) := Convex.affine_preimage (f := g) hC
    simpa [hpre] using this
  have hri :=
    (euclideanRelativeInterior_directSumSetEuclidean_eq_and_closure_eq
      (m := m) (p := p) (C1 := ({y} : Set (EuclideanSpace Real (Fin m))))
      (C2 := Cy y)).1
  have hri_singleton :
      euclideanRelativeInterior m ({y} : Set (EuclideanSpace Real (Fin m))) = {y} :=
    (euclideanRelativeInterior_eq_intrinsicInterior m {y}).trans
      (intrinsicInterior_singleton (𝕜 := Real) y)
  have hri' :
      euclideanRelativeInterior (m + p) (directSumSetEuclidean m p ({y}) (Cy y)) =
        directSumSetEuclidean m p ({y}) (euclideanRelativeInterior p (Cy y)) := by
    simpa [hri_singleton] using hri
  have himage :
      directSumSetEuclidean m p ({y}) (euclideanRelativeInterior p (Cy y)) =
        (fun z => e (y, z)) '' euclideanRelativeInterior p (Cy y) := by
    ext w; constructor
    · intro hw
      have hw' :
          w ∈ e '' Set.prod ({y} : Set (EuclideanSpace Real (Fin m)))
            (euclideanRelativeInterior p (Cy y)) := by
        simpa [directSumSetEuclidean_eq_image_appendAffineEquiv, e] using hw
      rcases hw' with ⟨⟨y', z'⟩, hmem, rfl⟩
      rcases hmem with ⟨hy', hz'⟩
      have hy' : y' = y := by
        simpa [Set.mem_singleton_iff] using hy'
      refine ⟨z', hz', ?_⟩
      simp [hy']
    · rintro ⟨z', hz', rfl⟩
      have hprod :
          (y, z') ∈ Set.prod ({y} : Set (EuclideanSpace Real (Fin m)))
            (euclideanRelativeInterior p (Cy y)) := by
        exact ⟨by simp, hz'⟩
      have : e (y, z') ∈
          e '' Set.prod ({y} : Set (EuclideanSpace Real (Fin m)))
            (euclideanRelativeInterior p (Cy y)) := by
        exact ⟨(y, z'), hprod, rfl⟩
      simpa [directSumSetEuclidean_eq_image_appendAffineEquiv, e] using this
  simpa [himage] using hri'

/-- An appended pair lies in the relative interior of a convex set if and only if its first
coordinate block lies in the relative interior of the domain of nonempty sections and its
second block lies in the relative interior of the corresponding section. -/
theorem euclideanRelativeInterior_mem_iff_relativeInterior_section (m p : Nat)
    (C : Set (EuclideanSpace Real (Fin (m + p)))) (hC : Convex Real C)
    (y : EuclideanSpace Real (Fin m)) (z : EuclideanSpace Real (Fin p)) :
    let append :
        EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin p) →
          EuclideanSpace Real (Fin (m + p)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm
          ((Fin.appendIsometry m p)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) z))
    let Cy : EuclideanSpace Real (Fin m) → Set (EuclideanSpace Real (Fin p)) :=
      fun y => {z | append y z ∈ C}
    let D : Set (EuclideanSpace Real (Fin m)) := {y | (Cy y).Nonempty}
    append y z ∈ euclideanRelativeInterior (m + p) C ↔
      y ∈ euclideanRelativeInterior m D ∧ z ∈ euclideanRelativeInterior p (Cy y) := by
  classical
  intro append Cy D
  let e := appendAffineEquiv m p
  let P : EuclideanSpace Real (Fin (m + p)) →ₗ[Real] EuclideanSpace Real (Fin m) :=
    (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin m))
        (M₂ := EuclideanSpace Real (Fin p))).comp e.symm.linear.toLinearMap
  have happend : ∀ y z, append y z = e (y, z) := by
    intro y z
    simp [append, appendAffineEquiv_apply, e]
  have hCy_eq : Cy = fun y => {z | e (y, z) ∈ C} := by
    funext y
    ext z
    simp [Cy, happend]
  have hD_eq : D = {y | Set.Nonempty {z | e (y, z) ∈ C}} := by
    ext y
    simp [D, hCy_eq]
  have hproj : D = P '' C ∧ P (e (y, z)) = y := by
    simpa [e, P, hD_eq] using
      (section_D_eq_image_projection (m := m) (p := p) (C := C) (y := y) (z := z))
  have hDproj : D = P '' C := hproj.1
  have hP : P (e (y, z)) = y := hproj.2
  have hriD :
      euclideanRelativeInterior m D =
        P '' euclideanRelativeInterior (m + p) C := by
    have hlin :=
      euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset
        (n := m + p) (m := m) (C := C) hC P
    simpa [hDproj] using hlin.1
  let M : AffineSubspace Real (EuclideanSpace Real (Fin (m + p))) :=
    AffineSubspace.mk' (e (y, 0)) (LinearMap.ker P)
  have hM :
      (M : Set _) = {w | P w = y} ∧
        (M : Set _) ∩ C = (fun z => e (y, z)) '' (Cy y) := by
    simpa [e, P, M, hCy_eq] using
      (section_fiber_affineSubspace_eq (m := m) (p := p) (C := C) (y := y))
  have hMset : (M : Set _) = {w | P w = y} := hM.1
  have hMC : (M : Set _) ∩ C = (fun z => e (y, z)) '' (Cy y) := hM.2
  have hMC_direct :
      (M : Set _) ∩ C = directSumSetEuclidean m p ({y}) (Cy y) := by
    have himage :
        directSumSetEuclidean m p ({y}) (Cy y) = (fun z => e (y, z)) '' (Cy y) := by
      ext w; constructor
      · intro hw
        have hw' :
            w ∈ e '' Set.prod ({y} : Set (EuclideanSpace Real (Fin m))) (Cy y) := by
          simpa [directSumSetEuclidean_eq_image_appendAffineEquiv, e] using hw
        rcases hw' with ⟨⟨y', z'⟩, hmem, rfl⟩
        rcases hmem with ⟨hy', hz'⟩
        have hy' : y' = y := by
          simpa [Set.mem_singleton_iff] using hy'
        refine ⟨z', hz', ?_⟩
        simp [hy']
      · rintro ⟨z', hz', rfl⟩
        have hprod :
            (y, z') ∈ Set.prod ({y} : Set (EuclideanSpace Real (Fin m))) (Cy y) := by
          exact ⟨by simp, hz'⟩
        have : e (y, z') ∈
            e '' Set.prod ({y} : Set (EuclideanSpace Real (Fin m))) (Cy y) := by
          exact ⟨(y, z'), hprod, rfl⟩
        simpa [directSumSetEuclidean_eq_image_appendAffineEquiv, e] using this
    exact hMC.trans himage.symm
  have hri_section :
      euclideanRelativeInterior (m + p) (directSumSetEuclidean m p ({y}) (Cy y)) =
        (fun z => e (y, z)) '' euclideanRelativeInterior p (Cy y) := by
    simpa [e, hCy_eq] using
      (euclideanRelativeInterior_section_image (m := m) (p := p) (C := C) (hC := hC) (y := y))
  constructor
  · intro hzC
    have hzC' : e (y, z) ∈ euclideanRelativeInterior (m + p) C := by
      simpa [happend] using hzC
    have hyD : y ∈ euclideanRelativeInterior m D := by
      have : y ∈ P '' euclideanRelativeInterior (m + p) C := by
        exact ⟨e (y, z), hzC', hP⟩
      simpa [hriD] using this
    have hMmem : e (y, z) ∈ (M : Set _) := by
      have : e (y, z) ∈ {w | P w = y} := by
        simpa [Set.mem_ofPred_eq] using hP
      simpa [hMset] using this
    have hM_nonempty :
        ((M : Set _) ∩ euclideanRelativeInterior (m + p) C).Nonempty := by
      exact ⟨e (y, z), ⟨hMmem, hzC'⟩⟩
    have hriM :
        euclideanRelativeInterior (m + p) ((M : Set _) ∩ C) =
          (M : Set _) ∩ euclideanRelativeInterior (m + p) C := by
      exact
        (euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq
            (n := m + p) (C := C) hC M hM_nonempty).1
    have hzMri : e (y, z) ∈ euclideanRelativeInterior (m + p) ((M : Set _) ∩ C) := by
      have : e (y, z) ∈ (M : Set _) ∩ euclideanRelativeInterior (m + p) C := by
        exact ⟨hMmem, hzC'⟩
      simpa [hriM] using this
    have hz_image :
        e (y, z) ∈ (fun z => e (y, z)) '' euclideanRelativeInterior p (Cy y) := by
      have : e (y, z) ∈
          euclideanRelativeInterior (m + p) (directSumSetEuclidean m p ({y}) (Cy y)) := by
        simpa [hMC_direct] using hzMri
      simpa [hri_section] using this
    rcases hz_image with ⟨z', hz', hzEq⟩
    have hpair : (y, z') = (y, z) := (appendAffineEquiv m p).injective hzEq
    have hz'' : z' = z := by
      simpa using congrArg Prod.snd hpair
    have hzCy : z ∈ euclideanRelativeInterior p (Cy y) := by
      simpa [hz''] using hz'
    exact ⟨hyD, hzCy⟩
  · rintro ⟨hyD, hzCy⟩
    have hyD' : y ∈ P '' euclideanRelativeInterior (m + p) C := by
      simpa [hriD] using hyD
    rcases hyD' with ⟨x, hxC, hxP⟩
    have hxM : x ∈ (M : Set _) := by
      have : x ∈ {w | P w = y} := by
        simpa [Set.mem_ofPred_eq] using hxP
      simpa [hMset] using this
    have hM_nonempty :
        ((M : Set _) ∩ euclideanRelativeInterior (m + p) C).Nonempty := by
      exact ⟨x, ⟨hxM, hxC⟩⟩
    have hriM :
        euclideanRelativeInterior (m + p) ((M : Set _) ∩ C) =
          (M : Set _) ∩ euclideanRelativeInterior (m + p) C := by
      exact
        (euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq
            (n := m + p) (C := C) hC M hM_nonempty).1
    have hz_image :
        e (y, z) ∈ (fun z => e (y, z)) '' euclideanRelativeInterior p (Cy y) := by
      exact ⟨z, hzCy, rfl⟩
    have hz_direct :
        e (y, z) ∈
          euclideanRelativeInterior (m + p) (directSumSetEuclidean m p ({y}) (Cy y)) := by
      simpa [hri_section] using hz_image
    have hzMri : e (y, z) ∈ euclideanRelativeInterior (m + p) ((M : Set _) ∩ C) := by
      simpa [hMC_direct] using hz_direct
    have hzMri' :
        e (y, z) ∈ (M : Set _) ∩ euclideanRelativeInterior (m + p) C := by
      simpa [hriM] using hzMri
    have hzC : e (y, z) ∈ euclideanRelativeInterior (m + p) C := hzMri'.2
    simpa [happend] using hzC

/-- Relative interior distributes over the finite Minkowski sum of convex sets. -/
lemma euclideanRelativeInterior_sum_eq (n m : Nat)
    (K : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin n)))
    (hK : ∀ i, Convex Real (K i)) :
    euclideanRelativeInterior n (∑ i, K i) =
      ∑ i, euclideanRelativeInterior n (K i) := by
  classical
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hconv0 : Convex Real (K 0) := hK 0
      have hconv_rest :
          Convex Real (∑ i : Fin (Nat.succ m), K (Fin.succ i)) := by
        have hA :
            ∀ i ∈ (Finset.univ : Finset (Fin (Nat.succ m))),
              Convex Real (K (Fin.succ i)) := by
          intro i _hi
          exact hK (Fin.succ i)
        simpa using
          (convex_sum (s := Finset.univ) (fun i => K (Fin.succ i)) hA)
      have hri_add :
          euclideanRelativeInterior n
              (K 0 + ∑ i : Fin (Nat.succ m), K (Fin.succ i)) =
            euclideanRelativeInterior n (K 0) +
              euclideanRelativeInterior n (∑ i : Fin (Nat.succ m), K (Fin.succ i)) := by
        exact
          (euclideanRelativeInterior_add_eq_and_closure_add_superset (n := n)
              (C1 := K 0)
              (C2 := ∑ i : Fin (Nat.succ m), K (Fin.succ i))
              hconv0 hconv_rest).1
      have ih' :
          euclideanRelativeInterior n (∑ i : Fin (Nat.succ m), K (Fin.succ i)) =
            ∑ i : Fin (Nat.succ m), euclideanRelativeInterior n (K (Fin.succ i)) := by
        apply ih
        intro i
        exact hK (Fin.succ i)
      calc
        euclideanRelativeInterior n (∑ i, K i) =
            euclideanRelativeInterior n
              (K 0 + ∑ i : Fin (Nat.succ m), K (Fin.succ i)) := by
          simp [Fin.sum_univ_succ]
        _ =
            euclideanRelativeInterior n (K 0) +
              euclideanRelativeInterior n (∑ i : Fin (Nat.succ m), K (Fin.succ i)) := hri_add
        _ =
            euclideanRelativeInterior n (K 0) +
              ∑ i : Fin (Nat.succ m), euclideanRelativeInterior n (K (Fin.succ i)) := by
          simp [ih']
        _ = ∑ i : Fin (Nat.succ (Nat.succ m)), euclideanRelativeInterior n (K i) := by
          simp [Fin.sum_univ_succ]

/-- Relative interior commutes with Minkowski subtraction for convex sets in `Fin n → ℝ`. -/
lemma intrinsicInterior_sub_eq (n : Nat) (C₁ C₂ : Set (Fin n → Real))
    (hC₁ : Convex Real C₁) (hC₂ : Convex Real C₂) :
    intrinsicInterior Real (C₁ - C₂) =
      intrinsicInterior Real C₁ - intrinsicInterior Real C₂ := by
  classical
  -- Transport to Euclidean space using `EuclideanSpace.equiv`.
  let E := EuclideanSpace Real (Fin n)
  let e : E ≃L[Real] (Fin n → Real) := EuclideanSpace.equiv (ι := Fin n) (𝕜 := Real)
  let C₁E : Set E := e ⁻¹' C₁
  let C₂E : Set E := e ⁻¹' C₂
  have hC₁E : Convex Real C₁E := hC₁.affine_preimage (e.toAffineEquiv.toAffineMap)
  have hC₂E : Convex Real C₂E := hC₂.affine_preimage (e.toAffineEquiv.toAffineMap)
  have hsubE : C₁E - C₂E = C₁E + (-C₂E) := sub_eq_add_neg C₁E C₂E
  have hnegE : euclideanRelativeInterior n (-C₂E) = -euclideanRelativeInterior n C₂E := by
    calc
      euclideanRelativeInterior n (-C₂E)
          = euclideanRelativeInterior n ((-1 : Real) • C₂E) := by
              exact congrArg (fun S : Set E => euclideanRelativeInterior n S)
                (Set.neg_eq_neg_one_smul (R := Real) C₂E)
      _ = (-1 : Real) • euclideanRelativeInterior n C₂E := by
            simpa using (euclideanRelativeInterior_smul n C₂E hC₂E (-1 : Real))
      _ = -euclideanRelativeInterior n C₂E := by
            exact (Set.neg_eq_neg_one_smul (R := Real) (euclideanRelativeInterior n C₂E)).symm
  have hriSubE :
      intrinsicInterior Real (C₁E - C₂E) =
        intrinsicInterior Real C₁E - intrinsicInterior Real C₂E := by
    calc
      intrinsicInterior Real (C₁E - C₂E)
          = euclideanRelativeInterior n (C₁E - C₂E) := by
              exact (euclideanRelativeInterior_eq_intrinsicInterior n (C₁E - C₂E)).symm
      _ = euclideanRelativeInterior n (C₁E + (-C₂E)) := by simp [hsubE]
      _ = euclideanRelativeInterior n C₁E + euclideanRelativeInterior n (-C₂E) := by
            simpa using
              (euclideanRelativeInterior_add_eq_and_closure_add_superset n C₁E (-C₂E) hC₁E
                    (hC₂E.neg)).1
      _ = euclideanRelativeInterior n C₁E + (-euclideanRelativeInterior n C₂E) := by
            simp [hnegE]
      _ = euclideanRelativeInterior n C₁E - euclideanRelativeInterior n C₂E := by
            simpa using
              (sub_eq_add_neg (euclideanRelativeInterior n C₁E)
                (euclideanRelativeInterior n C₂E)).symm
      _ = intrinsicInterior Real C₁E - intrinsicInterior Real C₂E := by
            rw [euclideanRelativeInterior_eq_intrinsicInterior,
              euclideanRelativeInterior_eq_intrinsicInterior]
  -- Push the statement back to `Fin n → ℝ`.
  have himage_sub : e '' (C₁E - C₂E) = (C₁ - C₂) := by
    ext x
    constructor
    · rintro ⟨y, ⟨y1, hy1, y2, hy2, rfl⟩, rfl⟩
      refine ⟨e y1, hy1, e y2, hy2, ?_⟩
      simp [sub_eq_add_neg, map_add, map_neg]
    · rintro ⟨x1, hx1, x2, hx2, rfl⟩
      refine ⟨e.symm x1 - e.symm x2, ?_, ?_⟩
      · refine ⟨e.symm x1, ?_, e.symm x2, ?_, rfl⟩ <;> simpa [C₁E, C₂E]
      · simp [sub_eq_add_neg, map_add, map_neg]
  have himage_sub_ri :
      e '' (intrinsicInterior Real (C₁E - C₂E)) = intrinsicInterior Real (C₁ - C₂) := by
    simpa [himage_sub] using
      (ContinuousLinearEquiv.image_intrinsicInterior (e := e) (s := C₁E - C₂E)).symm
  have himage_ri₁ : e '' intrinsicInterior Real C₁E = intrinsicInterior Real C₁ := by
    have : e '' C₁E = C₁ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨e.symm x, by simpa [C₁E] using hx, by simp⟩
    simpa [this] using (ContinuousLinearEquiv.image_intrinsicInterior (e := e) (s := C₁E)).symm
  have himage_ri₂ : e '' intrinsicInterior Real C₂E = intrinsicInterior Real C₂ := by
    have : e '' C₂E = C₂ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨e.symm x, by simpa [C₂E] using hx, by simp⟩
    simpa [this] using (ContinuousLinearEquiv.image_intrinsicInterior (e := e) (s := C₂E)).symm
  -- Map `hriSubE` by `e` and simplify.
  have : intrinsicInterior Real (C₁ - C₂) =
        intrinsicInterior Real C₁ - intrinsicInterior Real C₂ := by
    -- apply `e ''` to `hriSubE` and rewrite images.
    have := congrArg (fun s : Set E => e '' s) hriSubE
    -- `e '' intrinsicInterior (C₁E - C₂E)` is the LHS.
    -- For the RHS, use that `e` is linear: `e '' (A - B) = e '' A - e '' B`.
    -- Here we expand once with elementwise reasoning.
    -- First rewrite the LHS and the two single-set images:
    have hL : e '' intrinsicInterior Real (C₁E - C₂E) = intrinsicInterior Real (C₁ - C₂) := by
      simpa using himage_sub_ri
    have hR1 : e '' intrinsicInterior Real C₁E = intrinsicInterior Real C₁ := by
      simpa using himage_ri₁
    have hR2 : e '' intrinsicInterior Real C₂E = intrinsicInterior Real C₂ := by
      simpa using himage_ri₂
    -- Now compute the image of the set difference.
    have hImSub :
        e '' (intrinsicInterior Real C₁E - intrinsicInterior Real C₂E) =
          intrinsicInterior Real C₁ - intrinsicInterior Real C₂ := by
      ext x
      constructor
      · rintro ⟨y, ⟨y1, hy1, y2, hy2, rfl⟩, rfl⟩
        refine ⟨e y1, ?_, e y2, ?_, ?_⟩
        · -- `e y1 ∈ intrinsicInterior C₁`
          rw [← hR1]
          exact ⟨y1, hy1, rfl⟩
        · -- `e y2 ∈ intrinsicInterior C₂`
          rw [← hR2]
          exact ⟨y2, hy2, rfl⟩
        · simp [sub_eq_add_neg, map_add, map_neg]
      · rintro ⟨x1, hx1, x2, hx2, rfl⟩
        have hx1' : x1 ∈ e '' intrinsicInterior Real C₁E := by
          -- rewrite the target set using `hR1`
          -- (no `simp`, to avoid heavy typeclass search).
          rw [hR1]
          exact hx1
        have hx2' : x2 ∈ e '' intrinsicInterior Real C₂E := by
          rw [hR2]
          exact hx2
        rcases hx1' with ⟨y1, hy1, rfl⟩
        rcases hx2' with ⟨y2, hy2, rfl⟩
        refine ⟨y1 - y2, ⟨y1, hy1, y2, hy2, rfl⟩, ?_⟩
        simp [sub_eq_add_neg, map_add, map_neg]
    -- Finish by rewriting `this`.
    simpa [hL, hImSub] using this
  exact this

/-- Disjointness of intrinsic interiors is equivalent to `0` not lying in the intrinsic interior
of the Minkowski difference. -/
lemma disjoint_intrinsicInterior_iff_zero_not_mem_intrinsicInterior_sub (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ : Convex Real C₁) (hC₂ : Convex Real C₂) :
    Disjoint (intrinsicInterior Real C₁) (intrinsicInterior Real C₂) ↔
      (0 : Fin n → Real) ∉ intrinsicInterior Real (C₁ - C₂) := by
  rw [intrinsicInterior_sub_eq n C₁ C₂ hC₁ hC₂]
  exact Set.zero_notMem_sub_iff.symm
