/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# Constructing the free-forgetful resolution of modules

This leaf specializes the canonical adjunction resolution to the free-forgetful adjunction on
`ModuleCat R`. It owns the comonad, its augmented simplicial resolution, its evaluated and
underlying views, and their degreewise descriptions.
-/

@[expose] public section

open Opposite
open CategoryTheory
open CategoryTheory.SimplicialObject
open scoped Simplicial CategoryTheory.IteratedEndofunctor

universe u

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

/-- The comonad on `ModuleCat R` induced by the free-forgetful adjunction. -/
@[stacks 0G5T "free-forgetful comonad"]
noncomputable abbrev comonad : Comonad (ModuleCat R) := (ModuleCat.adj R).toComonad

/-- The endofunctor whose positive iterates form the free-forgetful resolution. -/
@[stacks 0G5U "free-forgetful resolution endofunctor"]
noncomputable abbrev functor : ModuleCat R ⥤ ModuleCat R := (comonad R).toFunctor

/-- The counit of the free-forgetful comonad. -/
@[stacks 0G5T "free-forgetful counit"]
noncomputable abbrev counit : functor R ⟶ 𝟭 (ModuleCat R) := (comonad R).ε

/-- The comultiplication of the free-forgetful comonad. -/
@[stacks 0G5U "free-forgetful comultiplication"]
noncomputable abbrev comultiplication : functor R ⟶ functor R ⋙ functor R := (comonad R).δ

/-- The `n`-th iterated face map of the free-forgetful resolution. -/
@[stacks 0G5U "free-forgetful resolution face maps"]
noncomputable abbrev face (n : ℕ) (j : Fin (n + 2)) :
    IteratedEndofunctor.obj (functor R) (n + 1) ⟶ IteratedEndofunctor.obj (functor R) n :=
  IteratedEndofunctor.face (counit R) n j

/-- The `n`-th iterated degeneracy map of the free-forgetful resolution. -/
@[stacks 0G5U "free-forgetful resolution degeneracy maps"]
noncomputable abbrev degeneracy (n : ℕ) (j : Fin (n + 1)) :
    IteratedEndofunctor.obj (functor R) n ⟶ IteratedEndofunctor.obj (functor R) (n + 1) :=
  IteratedEndofunctor.degeneracy (comultiplication R) n j

/- The underlying views of the evaluated free-forgetful resolution. -/
namespace underlying

end underlying

namespace evaluation

end evaluation

end CategoryTheory.ModuleCat.FreeForgetResolution
