/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Construction
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Extra codegeneracies on evaluated monad resolutions

A chosen retraction of the monad unit supplies the zeroth-coface extra codegeneracy on the
evaluated canonical resolution. The core API therefore takes a `SplitMono` for the unit; a monad
algebra is exposed only as a canonical source of that minimal datum.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe u v u' v'

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] {T : Monad C}

namespace Realizes

end Realizes

namespace Algebra

/-- The structure map of a monad algebra exhibits the monad unit at its underlying object as a
split monomorphism. -/
@[stacks 0FKS "algebra splitting of a monad unit"]
def unitSplitMono (A : Algebra T) : SplitMono (T.η.app A.A) where
  retraction := A.a
  id := A.unit

end Algebra

namespace cosimplicialResolution.eval

namespace splitUnit

variable {X : C} (h : SplitMono (T.η.app X))

/-- The clean degreewise map underlying the extra codegeneracy from a split unit. It first
separates the leading monad factor and then applies the positive iterate to the chosen
retraction. -/
@[stacks 0FKS "iterated retraction from a split monad unit"]
def iteratedRetraction (n : ℕ) :
    (T.toFunctor ⁺⦋n + 1⦌).obj X ⟶ (T.toFunctor ⁺⦋n⦌).obj X :=
  (IteratedEndofunctor.prependIso T.toFunctor n).inv.app X ≫
    (T.toFunctor ⁺⦋n⦌).map h.retraction

end splitUnit

end cosimplicialResolution.eval

end CategoryTheory.Monad
