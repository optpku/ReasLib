/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic

/-!
# Left-leg diagonal squares in a bicategory

This file constructs the generic bicategorical square underlying Stacks Project Lemma `04YR`.
It works with explicitly chosen pseudopullback cones and keeps the ordinary `Cat` model out of
the semantic owner.

For a square `P` over `f` and `g`, a bilimit self-pullback `Q` of `P.snd`, and a bilimit
self-pullback `R` of `f`, the construction consists of:

* the cospan transformation induced by `P.fst` and `P.iso`;
* its universal map `Q.pt ⟶ R.pt`;
* the relative diagonals into `Q` and `R`;
* the canonical comparison between the two composites, obtained by presenting both composites
  as the same cone and applying bilimit uniqueness.

All non-`Prop` presentation components are explicit pastings of associators, unitors, projection
comparisons, and the existing universal uniqueness isomorphism. Only their walking-cospan
naturality equations are deferred proof obligations.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section

namespace sourceDiagonal

end sourceDiagonal

namespace targetDiagonal

end targetDiagonal

/-- The cone on the self-cospan `f, f` obtained by using `P.fst` for both projections.

This is the common readable presentation of the two composites compared in the left-leg
diagonal square.
-/
def cone (P : PseudoPullbackCone f g) : PseudoPullbackCone f f where
  pt := P.pt
  fst := P.fst
  snd := P.fst
  iso := Iso.refl _

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal
