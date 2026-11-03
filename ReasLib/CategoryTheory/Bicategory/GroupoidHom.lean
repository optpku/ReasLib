/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-categories with groupoidal target

Natural transformations into a groupoid are invertible, so the corresponding hom-category in
`Cat` is itself a groupoid.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace Cat

/- Proof strategy: for a `2`-morphism `η`, every component of `η.toNatTrans` is invertible
because `D` is a groupoid. Use `NatIso.isIso_of_isIso_app`, form `asIso η.toNatTrans`, and lift
that natural isomorphism with `Cat.Hom.isoMk`; `Cat.Hom₂.ext` identifies its forward cell with
`η`. -/

end Cat

end CategoryTheory
