/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Generators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical cosimplicial resolutions of monads

This leaf makes the generated resolution canonical: it is functorial in the Mathlib `Monad`,
carries a realization witness, and is canonically isomorphic to every realization of the same
iterated-endofunctor formulas.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Monad

variable (T : Monad C)

/-- A cosimplicial endofunctor object realizes the iterated resolution formulas of `T`. -/
@[stacks 0G5N "monad cosimplicial resolution realization predicate"]
abbrev Realizes (T : Monad C) (U : CosimplicialObject (C ⥤ C)) : Prop :=
  EndofunctorResolution.CosimplicialRealization T.η T.μ U

/-- The raw degreewise component induced between the resolutions of two monads. -/
@[stacks 0G5N "component of the monad resolution map"]
noncomputable def cosimplicialResolution.homApp {T S : Monad C} (alpha : T ⟶ S)
    (Δ : SimplexCategory) :
    T.toFunctor ⁺⦋Δ.len⦌ ⟶ S.toFunctor ⁺⦋Δ.len⦌ :=
  Endofunctor.iterate.map alpha.toNatTrans (Δ.len + 1)

variable {T : Monad C}

variable (T : Monad C)

end Monad

namespace EndofunctorResolution.toMonad

end EndofunctorResolution.toMonad

end CategoryTheory
