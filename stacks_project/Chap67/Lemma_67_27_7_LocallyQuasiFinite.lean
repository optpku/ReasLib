/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite

/-!
# Locally quasi-finite morphisms of algebraic spaces

This module preserves the source-facing import surface for existing users
while exposing the canonical shared locally quasi-finite API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite -/
#check (AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}, (X ⟶ Y) → Prop)

/- AlgebraicGeometry.AlgebraicSpace.locallyQuasiFinite_iff -/

/- AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.spec -/

/- AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.id -/

/- AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.of_presheaf -/

end AlgebraicGeometry.AlgebraicSpace
