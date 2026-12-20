/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.ExtraDegeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Extra degeneracies on evaluated comonad resolutions

A chosen section of the comonad counit supplies Mathlib's initial extra degeneracy on the
evaluated canonical resolution.  The core API therefore takes a `SplitEpi` for the counit; a
coalgebra is exposed only as a convenient source of that minimal datum.  In particular, the
coalgebra coassociativity law is not forced on downstream constructions that do not need it.

The same leaf transports either endpoint convention across the canonical augmented isomorphism
from an arbitrary realization, after applying any functor on augmented simplicial objects.
-/

@[expose] public section

open CategoryTheory.SimplicialObject
open Opposite
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe u v u' v'

namespace CategoryTheory.Comonad

variable {C : Type u} [Category.{v} C] {G : Comonad C}

namespace Realizes

end Realizes

namespace Coalgebra

/-- The structure map of a coalgebra exhibits the comonad counit at its underlying object as a
split epimorphism. -/
@[stacks 08ND "coalgebra splitting of a comonad counit"]
def counitSplitEpi (A : Coalgebra G) : SplitEpi (G.ε.app A.A) where
  section_ := A.a
  id := A.counit

end Coalgebra

namespace simplicialResolution.eval

namespace splitCounit

variable {X : C} (h : SplitEpi (G.ε.app X))

/-- The clean degreewise map underlying the extra degeneracy from a split counit.  This owner is
stated directly on positive iterates, independently of the bundled evaluated resolution. -/
@[stacks 08ND "iterated section from a split comonad counit"]
def iteratedSection (n : ℕ) :
    (G.toFunctor ⁺⦋n⦌).obj X ⟶ (G.toFunctor ⁺⦋n + 1⦌).obj X :=
  (G.toFunctor ⁺⦋n⦌).map h.section_ ≫
    (IteratedEndofunctor.prependIso G.toFunctor n).hom.app X

end splitCounit

end simplicialResolution.eval

end CategoryTheory.Comonad
