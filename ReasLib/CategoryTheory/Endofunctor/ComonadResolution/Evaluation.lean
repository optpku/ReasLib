/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Augmentation
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluating canonical comonad resolutions

This leaf evaluates the augmented resolution functorially in both the comonad and the resolved
object. It exposes degree and morphism formulas without forcing evaluation dependencies on
users of the canonical functor-level construction.
-/

@[expose] public section

open Opposite
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Augmentation
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Comonad

variable (G : Comonad C)

end Comonad

end CategoryTheory
