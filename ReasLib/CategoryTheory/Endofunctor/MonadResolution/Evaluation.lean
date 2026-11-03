/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Augmentation
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.Composition.Pointwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluating canonical monad resolutions

This leaf evaluates the augmented resolution functorially in both the monad and the resolved
object. It exposes degree and morphism formulas without forcing evaluation dependencies on
users of the canonical functor-level construction.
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

end Monad

end CategoryTheory
