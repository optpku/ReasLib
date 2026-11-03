/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AssociatedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.OverPostScheme
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.CategoryTheory.Sites.Ringed.Equivalence
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Ringed localization of groupoid fibrations

Localization of the associated site at an object identifies its restricted
structure sheaf with the structure sheaf of the big site of the underlying scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
