/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring homomorphisms as additive functors

A ring homomorphism induces a functor between the corresponding one-object preadditive
categories.  Its map on the unique Hom group is the original ring homomorphism, so the functor is
additive and can be bundled as an `AdditiveFunctor`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace RingHom

variable {R : Type u} {A : Type v} [Ring R] [Ring A]

/- Proof strategy: unfold `Functor.Additive`; on the unique Hom group the functor map is `f`, so
the required equality is `f.map_add`. -/

end RingHom
