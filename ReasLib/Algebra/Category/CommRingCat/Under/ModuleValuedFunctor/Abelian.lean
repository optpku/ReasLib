/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor

/-!
# Componentwise equality of module-valued functor morphisms

A morphism of module-valued functors is determined by its linear component at each
algebra. This module proves that fact as a private extensionality lemma and
re-exports the module-valued functor interfaces and the computation of `Ext`
by injective resolutions in Mathlib.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

/-- Module-valued-functor morphisms are equal when all their components are equal. -/
private theorem hom_ext {F G : ModuleValuedFunctor.{u, v} A} {f g : Hom F G}
    (h : ∀ B, f.app B = g.app B) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  congr
  funext B
  exact h B

end ModuleValuedFunctor
