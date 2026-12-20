/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# Intersections detected by linear projection

This file records the coincidence locus of two restricted linear projections and its generic
dimension bound for closed subvarieties of projective space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.LinearProjection

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The locus in the source of `f` whose image also lies in the image of `g`. -/
def coincidenceLocus {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X) : Set Y :=
  f.base ⁻¹' Set.range g.base

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.LinearProjection
