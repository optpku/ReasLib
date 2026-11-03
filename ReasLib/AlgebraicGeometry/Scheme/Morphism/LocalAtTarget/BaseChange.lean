/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic

/-!
# Base change of properties local on the target

This file gives base-change criteria for morphism properties of schemes that
are local on the target in the standard Grothendieck topologies.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace CategoryTheory.MorphismProperty.IsLocalAtTarget

variable {P : MorphismProperty Scheme.{u}}
  {X Y X' Y' : Scheme.{u}}
  {f : X ⟶ Y} {g : Y' ⟶ Y} {i : X' ⟶ X} {f' : X' ⟶ Y'}

end CategoryTheory.MorphismProperty.IsLocalAtTarget
