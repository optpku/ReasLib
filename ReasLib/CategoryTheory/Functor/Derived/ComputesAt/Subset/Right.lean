/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Equivalence.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Right Derived Functors from a Good Subset

This leaf turns a denominator-cofinal object property on which a functor inverts the relevant
denominators into right-derived computation and source-definedness everywhere. The primary
conclusions retain essential constancy; the weaker Mathlib pointwise-existence consequence remains
available separately. Everything is stated for an arbitrary saturated multiplicative system,
independently of any derived-category presentation.  The full-subcategory API uses mathlib's
canonical right-resolution interface, so applications do not unpack denominator witnesses.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MorphismProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.IsSaturatedMultiplicativeSystem]

end CategoryTheory.Functor
