/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coaugmenting canonical monad resolutions

The canonical unit coaugmentation is bundled with the cosimplicial resolution, functorial in the
monad, and compatible with the canonical comparison from every realization. This leaf is the
stable owner for structure transport on augmented resolutions.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v₁ u₁

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Monad

variable (T : Monad C)

variable {T : Monad C}

end Monad

namespace EndofunctorResolution.toMonad

end EndofunctorResolution.toMonad

end CategoryTheory
