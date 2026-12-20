/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Loci associated to syntomic morphisms

This module defines the closed-fiber complete-intersection locus and the open syntomic locus of a
scheme morphism, together with their behavior under arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S S' : Scheme.{u}}

/-- The locus of points whose closed fiber local ring is a complete intersection over the residue
field of the image point. -/
def fiberCompleteIntersectionLocus (f : X ⟶ S) : Set X :=
  {x | f.closedFiberCompleteIntersectionAt x}

/-- A point belongs to the closed-fiber complete-intersection locus exactly when its closed fiber
local ring is a complete intersection over the residue field of its image. -/
theorem mem_fiberCompleteIntersectionLocus (f : X ⟶ S) (x : X) :
    x ∈ f.fiberCompleteIntersectionLocus ↔ f.closedFiberCompleteIntersectionAt x := Iff.rfl

end AlgebraicGeometry.Scheme.Hom
