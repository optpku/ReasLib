module

public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
public import ReasLib.Analysis.Normed.ClosedBall
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.Topology
import ReasLib.Data.Set.Fin
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.Tactic.NormNum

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
