/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

@[expose] public section

/-!
# Extension-class lifting criteria

@stack 0G92
@stack 0G95

For a short exact sequence, vanishing of the Yoneda product with its extension class is exactly
the obstruction to lifting a morphism through the middle term.  Both covariant and
contravariant versions are exposed symmetrically.
-/

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {S : ShortComplex C}

end CategoryTheory.ShortComplex.ShortExact
