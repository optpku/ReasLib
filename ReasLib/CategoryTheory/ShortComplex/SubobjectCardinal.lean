/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Subobject.Cardinal

@[expose] public section

/-!
# Subobject Cardinals in Short Exact Sequences

The two cardinal inequalities for a short exact sequence are exposed as specializations of the
subobject-lattice comparison API for monomorphisms and epimorphisms.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C]

section Mono

variable [HasZeroMorphisms C] {S : ShortComplex C}

end Mono

section Abelian

variable [Abelian C] {S : ShortComplex C}

end Abelian

end CategoryTheory.ShortComplex.ShortExact
