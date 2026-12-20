/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bicategorical equivalences induced by equality

This leaf packages equality transport between bicategory objects as the canonical
adjoint equivalence and exposes its stable morphism-level computations.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Bicategory

/-- An equality of bicategory objects determines the canonical adjoint equivalence carried by
`eqToHom` in both directions. -/
@[stacks 0040 "equivalence induced by object equality"]
def eqToEquivalence {x y : B} (h : x = y) : x ≌ y :=
  h ▸ Equivalence.id x

end Bicategory

end CategoryTheory
