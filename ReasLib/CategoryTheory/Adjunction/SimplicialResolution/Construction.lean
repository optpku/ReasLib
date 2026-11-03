/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Evaluation
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
@stack 08ND

# Constructing simplicial resolutions from adjunctions

An adjunction determines a comonad and hence a canonical augmented simplicial resolution.
This leaf owns the resolution, its face and degeneracy formulas, the two functor-level
compositions, and their uncontracted pointwise evaluations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe uA uS vA vS

namespace CategoryTheory.Adjunction.SimplicialResolution

variable {A : Type uA} {S : Type uS} [Category.{vA} A] [Category.{vS} S]
variable {U : S ⥤ A} {V : A ⥤ S}

end CategoryTheory.Adjunction.SimplicialResolution
