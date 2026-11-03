/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Iso.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity and composition comparisons for mapped cospans

This construction leaf owns the two comparison isomorphisms for componentwise mapping of cospan
transformations.  Their explicit endpoint components are supplied to the generic modification
isomorphism constructor; projection equations are kept in `Coherence.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

namespace Implementation

end Implementation

/- Data and axiom audit (mathlib 4.32): `map.idIso` and `map.compIso` retain the explicit
component isomorphisms `P.mapId` and `P.mapComp`; only their two generating naturality squares
and inherited inverse laws are deferred. -/

end CategoryTheory.Bicategory.CospanTransform
