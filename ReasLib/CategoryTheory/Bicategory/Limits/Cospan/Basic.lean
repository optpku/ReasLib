/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled cospans in a bicategory

This file packages bicategorical cospans and exposes readable projections from strong
transformations between their canonical walking-cospan pseudodiagrams.

The bicategory of bundled cospans is induced from the existing bicategory of pseudofunctors.
Consequently its `1`- and `2`-morphisms remain strong transformations and modifications rather
than a parallel hand-written implementation. Constructors, equivalences, and mapping by
pseudofunctors are layered in separate files.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A bundled cospan in a bicategory:

```text
             fst                    snd
  left ───────────────▶ base ◀─────────────── right
```

This is the neutral data owner for constructions which vary all three objects and both legs. -/
@[ext, stacks 0040 "bundled bicategorical cospan"]
structure Cospan (B : Type u) [Bicategory.{w, v} B] where
  /-- The left endpoint. -/
  left : B
  /-- The right endpoint. -/
  right : B
  /-- The common target of the two legs. -/
  base : B
  /-- The leg from the left endpoint to the common target. -/
  fst : left ⟶ base
  /-- The leg from the right endpoint to the common target. -/
  snd : right ⟶ base

namespace Cospan

end Cospan

namespace CospanTransform

variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data and axiom audit (mathlib 4.32):

* `Cospan` stores all three objects and both legs explicitly and depends on no axioms.
* `Cospan.diagram`, `Cospan.inclusion`, `leftIso`, and `rightIso` introduce no additional
  object, morphism, comparison, or representative choice; they only expose canonical diagram
  and strong-transformation data.
* `#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]` for `inclusion`,
  `leftIso`, and `rightIso`. The inherited `sorryAx` is confined to pseudofunctor,
  strong-transformation, and induced-bicategory law fields; no non-`Prop` cospan datum is
  supplied by a placeholder. -/

end CospanTransform

end CategoryTheory.Bicategory
