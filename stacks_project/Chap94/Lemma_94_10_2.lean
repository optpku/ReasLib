/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
import StacksCheckRecall

/-!
# Equivalence-invariance of having a morphism property

A property `P` as in Definition 94.10.1 is invariant under 2-commutative
squares of 1-morphisms of groupoid fibrations over `(Sch/S)_fppf` whose
horizontal arrows are equivalences.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- Lemma 94.10.2: let `S` be an object of `Sch_fppf`. Let `P` be as in
Definition 94.10.1: stable under base change and fppf local on the target.
Consider a 2-commutative diagram of 1-morphisms of
categories fibred in groupoids over `(Sch/S)_fppf`, with horizontal arrows
equivalences `eX : X' ≌ X` and `eY : Y' ≌ Y` and vertical arrows `f : X ⟶ Y`
and `f' : X' ⟶ Y'`. Assume `f` is representable by algebraic spaces
(equivalently `f'`, by Lemma 94.9.3). Then `has P f` if and only if
`has P f'`. -/

end AlgebraicGeometry.Groupoids.Hom
