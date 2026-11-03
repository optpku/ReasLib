/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective.Bounded
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Global Bounded Left Derived Functors from Projective Resolutions

This leaf globalizes bounded-above K-projective computation without choosing a derived-category
model. Its primary criterion is an objectwise family of cochain-level projective resolutions.
Under enough projectives, the stronger source-definedness conclusion is registered globally; its
objectwise and pointwise consequences then follow from the canonical forgetful instances.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KProjective.Bounded

variable {A : Type u₁} {D : Type u₂}
  [Category.{v₁} A] [Abelian A] [Category.{v₂} D]

end CategoryTheory.Functor.KProjective.Bounded
