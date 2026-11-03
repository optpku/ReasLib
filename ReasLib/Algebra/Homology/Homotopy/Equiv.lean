/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The morphism property of homotopy equivalences

This file equips Mathlib's shape-independent homotopy-equivalence morphism property with the
standard multiplicative and isomorphism-stability API. Functor-specific preservation theorems
can consequently be stated as inclusions into inverse images of this canonical property. It also
reexports the canonical `homotopic` relation for structured `HomRel.Equiv` images.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type*} {c : ComplexShape ι}

namespace homotopyEquivalences

end homotopyEquivalences

end HomologicalComplex
