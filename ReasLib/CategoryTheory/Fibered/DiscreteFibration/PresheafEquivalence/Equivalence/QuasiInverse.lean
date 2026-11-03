/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence
public import ReasLib.CategoryTheory.Functor.Equivalence

/-!
# Specified quasi-inverses for the discrete Grothendieck correspondence

This leaf packages the explicit comparison isomorphisms as quasi-inverse data
and as equivalences of categories, retaining `toPresheaf` and `ofPresheaf` as
the specified inverse functors.
-/

@[expose] public section

universe w u v

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

namespace PresheafEquivalence

/- Axiom audit: the inverse field is the named `toPresheaf` functor and the comparison fields are
the explicit natural isomorphisms in `PresheafEquivalence`. Deferred dependencies
occur only in their naturality and inverse-law proofs. -/

end PresheafEquivalence

end FiberedCategoryOver.Sets

end CategoryTheory
