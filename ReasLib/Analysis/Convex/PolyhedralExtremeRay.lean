/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtremeRay
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Analysis.Convex.ExtremeRay.FiniteGeneration
import ReasLib.Analysis.Convex.MinkowskiWeyl

/-!
# Extreme rays of polyhedral cones and polyhedra

For a cone given by finitely many homogeneous inequalities, an extreme ray
is a generated half-line that is an edge. The cone predicate allows carriers
with lineality. For a nonempty pointed polyhedron, the extreme rays are
those of its recession cone. In both cases a nonzero replacement generator
on the same ray preserves the predicate.

A polyhedral cone with trivial lineality has a finite generating family of
extreme rays.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.11 and 3.12.
-/

public section

variable {n : ℕ}

/-- A generator determines an extreme ray of a polyhedral cone when its half-line is an edge
of the cone. Here polyhedrality means a finite homogeneous linear-inequality presentation
and allows lineality. -/
structure IsExtremeRayOfPointedPolyhedralCone
    (C : Set (Fin n → ℝ)) (r : Fin n → ℝ) : Prop where
  /-- The ambient cone has a finite homogeneous linear-inequality presentation. -/
  polyhedral : is_polyhedral_cone C
  /-- The generator `r` determines an extreme ray of the ambient cone. -/
  isExtremeRay : IsExtremeRayOfCone C r

/-- A generator determines an extreme ray of a cone with a homogeneous polyhedral carrier
when its generated half-line is an edge of that carrier. -/
def IsExtremeRayOfPointedPolyhedralCone.of_isEdgeOf
    {C : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (hC : is_polyhedral_cone C)
    (hEdge : IsEdgeOf C (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) :
    IsExtremeRayOfPointedPolyhedralCone C r :=
  ⟨hC, hEdge⟩

/-- An extreme ray of a pointed polyhedral cone is, in particular, an extreme ray of the ambient
cone. -/
theorem IsExtremeRayOfPointedPolyhedralCone.toIsExtremeRayOfCone
    {C : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedralCone C r) :
    IsExtremeRayOfCone C r :=
  h.isExtremeRay

/-- An extreme ray of a pointed polyhedral cone is, in particular, an edge of the ambient cone
along the generated half-line. -/
theorem IsExtremeRayOfPointedPolyhedralCone.toIsEdgeOf
    {C : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedralCone C r) :
    IsEdgeOf C (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
  h.isExtremeRay

/-- A generator determines an extreme ray of a polyhedral cone exactly when the carrier is
homogeneously polyhedral and the generated half-line is an edge. This convention allows
lineality in the carrier. -/
theorem isExtremeRayOfPointedPolyhedralCone_iff
    {C : Set (Fin n → ℝ)} {r : Fin n → ℝ} :
    IsExtremeRayOfPointedPolyhedralCone C r ↔
      is_polyhedral_cone C ∧ IsExtremeRayOfCone C r := by
  constructor
  · intro h
    exact ⟨h.polyhedral, h.isExtremeRay⟩
  · rintro ⟨hC_polyhedral, hr_extreme⟩
    exact IsExtremeRayOfPointedPolyhedralCone.of_isEdgeOf hC_polyhedral
      (isExtremeRayOfCone_iff.mp hr_extreme)

/-- Extreme-ray generators of a pointed polyhedral cone are invariant under replacing the
generator by another nonzero vector on the same ray. -/
theorem isExtremeRayOfPointedPolyhedralCone_of_sameRay
    {C : Set (Fin n → ℝ)} {r r' : Fin n → ℝ}
    (hr : IsExtremeRayOfPointedPolyhedralCone C r)
    (hsame : SameRay ℝ r r')
    (hr'_ne : r' ≠ 0) :
    IsExtremeRayOfPointedPolyhedralCone C r' := by
  -- Keep the ambient pointed-polyhedral hypothesis and transport only the edge witness.
  exact ⟨hr.polyhedral, isExtremeRayOfCone_of_sameRay hr.isExtremeRay hsame hr'_ne⟩

/-- A generator determines an extreme ray of a nonempty pointed polyhedron when it generates an
extreme ray of its recession cone. -/
@[expose] def IsExtremeRayOfPointedPolyhedron
    (P : Set (Fin n → ℝ)) (r : Fin n → ℝ) : Prop :=
  P.Nonempty ∧ is_polyhedron P ∧ is_pointed ℝ P ∧
    IsExtremeRayOfCone (recessionCone ℝ P) r

/-- A pointed-polyhedron extreme ray carries the nonemptiness of the polyhedron. -/
theorem IsExtremeRayOfPointedPolyhedron.nonempty
    {P : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedron P r) :
    P.Nonempty :=
  h.1

/-- A pointed-polyhedron extreme ray carries the ambient polyhedron hypothesis. -/
theorem IsExtremeRayOfPointedPolyhedron.polyhedral
    {P : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedron P r) :
    is_polyhedron P :=
  h.2.1

/-- A pointed-polyhedron extreme ray carries the ambient pointedness hypothesis. -/
theorem IsExtremeRayOfPointedPolyhedron.pointed
    {P : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedron P r) :
    is_pointed ℝ P :=
  h.2.2.1

/-- A pointed-polyhedron extreme ray is an extreme ray of the recession cone. -/
theorem IsExtremeRayOfPointedPolyhedron.isExtremeRay
    {P : Set (Fin n → ℝ)} {r : Fin n → ℝ}
    (h : IsExtremeRayOfPointedPolyhedron P r) :
    IsExtremeRayOfCone (recessionCone ℝ P) r :=
  h.2.2.2

/-- A pointed-polyhedron extreme ray requires a nonempty polyhedron with trivial lineality and
an extreme ray of its recession cone. -/
theorem isExtremeRayOfPointedPolyhedron_iff
    {P : Set (Fin n → ℝ)} {r : Fin n → ℝ} :
    IsExtremeRayOfPointedPolyhedron P r ↔
      P.Nonempty ∧ is_polyhedron P ∧ is_pointed ℝ P ∧
        IsExtremeRayOfCone (recessionCone ℝ P) r := by
  rfl

/-- Same-ray invariance for extreme rays of pointed polyhedra, provided the new generator is
nonzero. -/
theorem isExtremeRayOfPointedPolyhedron_of_sameRay
    {P : Set (Fin n → ℝ)} {r r' : Fin n → ℝ}
    (hr : IsExtremeRayOfPointedPolyhedron P r)
    (hsame : SameRay ℝ r r')
    (hr'_ne : r' ≠ 0) :
    IsExtremeRayOfPointedPolyhedron P r' := by
  -- Preserve the ambient pointed-polyhedron data and transport the recession-cone edge witness.
  exact ⟨hr.nonempty, hr.polyhedral, hr.pointed,
    isExtremeRayOfCone_of_sameRay hr.isExtremeRay hsame hr'_ne⟩

/-- Every pointed polyhedral cone has a finite generating family made of
extreme-ray generators. -/
lemma existsExtremeRayGeneratingFamilyOfPointedPolyhedralCone
    (C : Set (Fin n → ℝ))
    (hC_polyhedral : is_polyhedral_cone C)
    (hC_pointed : is_pointed ℝ C) :
    ∃ k : ℕ, ∃ gen : Fin k → Fin n → ℝ,
      C = Conic.finitelyGeneratedCone (R := ℝ) gen ∧
        ∀ s : Fin k, IsExtremeRayOfCone C (gen s) := by
  rcases finitely_generated_cone_iff_polyhedral_cone.mpr hC_polyhedral with ⟨q, R, hR⟩
  let rays : Fin q → Fin n → ℝ := fun j i ↦ R i j
  have hC_eq : C = Conic.finitelyGeneratedCone (R := ℝ) rays := by
    calc
      C = (matrix_cone R : Set (Fin n → ℝ)) := hR
      _ = Conic.finitelyGeneratedCone (R := ℝ) rays := (Matrix.coe_columnCone_eq_hull_range rays).symm
  exact existsExtremeRayGeneratingFamilyOfPointedFiniteCone C hC_pointed rays hC_eq
