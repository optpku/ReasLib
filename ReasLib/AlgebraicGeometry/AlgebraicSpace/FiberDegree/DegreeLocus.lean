/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.DegreeLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Degree-at-least loci of morphisms from schemes to algebraic spaces

The points where a represented fibre has degree at least a given natural number
form a decreasing sequence of loci. For flat, locally finitely presented,
separated, locally quasi-finite morphisms these loci define open subspaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {W : Over S}

/-- The set of points of `X` at which the represented fibre of `f` has degree at
least `d`. -/
def degreeAtLeastLocus (f : ofOver W ⟶ X) (d : ℕ) : Set (Points X) :=
  {x | ∃ p : FieldValuedPoint X, Points.mk p = x ∧
    (fieldValuedPointPullbackSnd f p).HasDegreeAtLeast d}

/-- Membership in `degreeAtLeastLocus f d` means some field-valued representative
has fibre degree at least `d`. -/
theorem mem_degreeAtLeastLocus (f : ofOver W ⟶ X) (d : ℕ) (x : Points X) :
    x ∈ degreeAtLeastLocus f d ↔
      ∃ p : FieldValuedPoint X, Points.mk p = x ∧
        (fieldValuedPointPullbackSnd f p).HasDegreeAtLeast d :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace
