/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.BaseChange
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {ι : Type u}
variable (A : ι → Type u) [∀ i, CommRing (A i)]
variable {𝓖 : Type v} [Category.{w} 𝓖] [HasZeroMorphisms 𝓖] [HasKernels 𝓖]
variable {𝓕 : ι → Type v} [∀ i, Category.{w} (𝓕 i)]
  [∀ i, HasZeroMorphisms (𝓕 i)] [∀ i, HasKernels (𝓕 i)]

variable (e : 𝓖 ≌ ((i : ι) → 𝓕 i))
variable (modules : ModuleCat.{u} (∀ i, A i) ≌ ((i : ι) → ModuleCat.{u} (A i)))
variable (underline : ModuleCat.{u} (∀ i, A i) ⥤ 𝓖)
variable (underlines : (i : ι) → ModuleCat.{u} (A i) ⥤ 𝓕 i)
variable (compatibility : underline ⋙ e.functor ≅ modules.functor ⋙ Functor.pi underlines)

namespace ModuleValuedFunctor

end ModuleValuedFunctor
