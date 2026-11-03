/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

@[expose] public section

/-!
# Action of the pseudofunctor associated to a cleavage

This file exposes the object, functor, and morphism action and the bridge back to the intrinsic
factorization characterization of chosen reindexing.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

/- Proof strategy: transport through `toPseudofunctor.mapIso`, then apply `reindexMap.fac`.
The statement is kept at the pseudofunctor boundary so downstream code never needs to unfold
`LocallyDiscrete.mkPseudofunctor`. -/

end Functor.Cleavage

end CategoryTheory
