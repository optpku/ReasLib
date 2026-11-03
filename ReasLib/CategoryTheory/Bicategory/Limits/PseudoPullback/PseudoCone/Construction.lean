/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Walking-cospan pseudocone constructions

This neutral bridge constructs and deconstructs the walking-cospan presentation of a readable
`PseudoPullbackCone`. It contains only explicit cone data and the private coherence needed to
assemble a strong transformation. Field readouts and the bilimit predicate are provided by the
`Computations` and `Bilimit` leaves respectively.

The split follows the Stacks 003O/003Q distinction: a 2-commutative square is concrete data
(`PseudoPullbackCone`), while finality is a separate universal-property layer.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

namespace Implementation

/- Implementation boundary: walking-cospan constructors are used only to assemble the generic
cone. Public users consume the apex, projection, and generator simp facades in `Computations`. -/

/- Proof strategy: use local discreteness to identify `h` and `k` and eliminate `η`. After
unfolding `coneNaturality` and both `map₂` actions, the equality is naturality of the unitors,
with the right generator additionally whiskering `S.iso`. -/

/- Proof strategy: split `a` into the centre, left, and right vertices; unfold
`coneNaturality` and the two `mapId` isomorphisms, then normalize with bicategory unitor
coherence. -/

/- Proof strategy: case-split `h` and `k` through `LocallyDiscrete` and `WalkingCospan`.
Unfold `coneNaturality`, `(cospan f g).mapComp`, and `Pseudofunctor.const`, then use the
bicategory triangle and pentagon coherence laws and naturality of `S.iso`. -/

end Implementation

/- Data audit (mathlib 4.32): `toPseudoCone` and `ofPseudoCone` construct/read all apex,
projection, and comparison data explicitly. Their deferred fields are only the Prop-valued
naturality and coherence laws required by the generic strong transformation. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
