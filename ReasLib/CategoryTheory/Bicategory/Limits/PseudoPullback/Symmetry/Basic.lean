/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Symmetry of readable pseudopullback-cone data

Reversing the two legs of a cospan reverses a readable pseudopullback cone without changing
its apex. This leaf contains only the presentation-level operation and its field computations;
transport of the bilimit property is layered separately.

No morphism of cone bicategories is needed for this data operation: `swap` acts directly on
the four concrete fields of `PseudoPullbackCone`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/-- Reverse the two legs of a readable pseudopullback cone. The apex is unchanged, the two
projections are exchanged, and the comparison isomorphism is inverted. -/
def swap (P : PseudoPullbackCone f g) : PseudoPullbackCone g f where
  pt := P.pt
  fst := P.snd
  snd := P.fst
  iso := P.iso.symm

/- Data and axiom audit (mathlib 4.32): `swap` copies the apex and projections directly and
applies `Iso.symm` to the stored comparison. Its non-`Prop` data therefore introduces no choice
and no `sorryAx`; all deferred content is confined to equality statements. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
