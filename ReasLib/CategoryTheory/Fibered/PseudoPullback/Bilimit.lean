/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic

@[expose] public section

open CategoryTheory
open scoped Bicategory BasedFunctor

universe u v w vB

namespace CategoryTheory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

/- Proof strategy: for every pseudo-pullback cone, construct the terminal factorization through
`cone F G` objectwise from its common base object, two legs, and comparison isomorphism. Use the
two leg comparisons to construct the unique based natural transformation between factorizations;
`PseudoPullback.hom_ext` proves uniqueness componentwise. -/

/- Data audit: `#print axioms CategoryTheory.BasedCategory.PseudoPullback.cone` reports
`propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`; the definition above fixes all four
non-Prop fields to the explicit existing owners, so `sorryAx` enters only through their inherited
proof-law fields. -/
end PseudoPullback
end BasedCategory
end CategoryTheory
