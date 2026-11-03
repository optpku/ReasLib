/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphism Closure for Computing Pointwise Derived Values

The pointwise condition that an object already computes a derived value is invariant under
isomorphism.  This leaf records the object-property instances and direct transport lemmas without
assuming a shift or triangulated structure.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.ContainsIdentities]

end CategoryTheory
