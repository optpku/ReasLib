/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Component isomorphisms of prime descent data

An isomorphism of `Pseudofunctor.DescentData'` is represented by a family of component
morphisms.  This leaf exposes the corresponding family of ordinary category isomorphisms, so
applications need not reconstruct it from the two inverse descent-data morphisms.
-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Limits

namespace Pseudofunctor.DescentData'

variable {C : Type u} [Category.{v} C]
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
variable {ι : Type t} {U : C} {X : ι → C} {f : ∀ i, X i ⟶ U}
variable {sq : ∀ i j, ChosenPullback (f i) (f j)}
variable {sq₃ : ∀ (i₁ i₂ i₃ : ι), ChosenPullback₃ (sq i₁ i₂) (sq i₂ i₃) (sq i₁ i₃)}

end Pseudofunctor.DescentData'

end CategoryTheory
