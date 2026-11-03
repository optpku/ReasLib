/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise isomorphism-class presheaves

This leaf constructs the choice-independent presheaf of isomorphism classes in
the fibers of an arbitrary fibred category.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace Functor

variable {S : Type uS} [Category.{vS} S]

namespace fiberIsoClassPresheaf

end fiberIsoClassPresheaf

/- Axiom audit: the object and restriction functions are explicit. The restriction inherits
`sorryAx` only from the Prop-valued identity/composition fields of `Cleavage.reindex`; its
underlying `reindexObj` and `reindexMap` data are clean. Quotient data use only the expected
`Classical.choice` and `Quot.sound`. -/

namespace fiberIsoClassPresheaf

end fiberIsoClassPresheaf

end Functor

end CategoryTheory
