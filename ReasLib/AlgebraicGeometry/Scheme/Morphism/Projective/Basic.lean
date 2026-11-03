/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Projective scheme morphisms

This file defines presentations of projective, H-projective, and locally projective scheme
morphisms using projective-bundle and relative-projective-space data.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A presentation of `f` as a closed immersion into a chosen projective bundle over its target. -/
structure ProjectivePresentation
    {P : Scheme.{u}} (f : X ⟶ S) (π : P ⟶ S) (i : X ⟶ P) : Prop where
  /-- The comparison morphism is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The comparison morphism lies over `f`. -/
  comp_eq : i ≫ π = f

namespace ProjectivePresentation

variable {P : Scheme.{u}} {π : P ⟶ S} {i : X ⟶ P}

/-- A closed immersion over the base morphism determines a projective presentation. -/
def ofClosedImmersion
    (h_i : IsClosedImmersion i) (h_comp : i ≫ π = f) :
    ProjectivePresentation f π i :=
  ⟨h_i, h_comp⟩

end ProjectivePresentation

end

end AlgebraicGeometry
