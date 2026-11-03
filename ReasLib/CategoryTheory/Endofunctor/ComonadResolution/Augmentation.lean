/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0G5N

# Augmenting canonical comonad resolutions

The canonical counit augmentation is bundled with the simplicial resolution, functorial in the
comonad, and compatible with the canonical comparison from every realization. This leaf is the
stable owner for structure transport on augmented resolutions.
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

variable {G : Comonad C}

end Comonad

namespace EndofunctorResolution.toComonad

end EndofunctorResolution.toComonad

end CategoryTheory
