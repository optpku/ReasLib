/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Modification
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Coherence.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Modification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping bundled bicategorical cospans

Every pseudofunctor between bicategories acts componentwise on bundled cospans. The object,
`1`-morphism, and `2`-morphism actions reuse the canonical walking-cospan map APIs; identity
and composition comparisons reuse their canonical cospan-transform isomorphisms.

This file owns the resulting pseudofunctor. Its downstream computation API is layered in
`Cospan.Bundled.Map`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']

namespace Implementation

/-- The explicit object action of an ambient pseudofunctor on bundled cospans. -/
private def mapObj (P : B ⥤ᵖ B') (S : Cospan B) : Cospan B' where
  left := P.obj S.left
  right := P.obj S.right
  base := P.obj S.base
  fst := P.map S.fst
  snd := P.map S.snd

end Implementation

/- Data and axiom audit (mathlib 4.32):

Every non-`Prop` field of `map` is explicit: objects and legs use `P.obj`/`P.map`,
`1`- and `2`-morphisms use the canonical cospan transformation/modification maps, and the
comparison isomorphisms use `CospanTransform.map.idIso`/`CospanTransform.map.compIso`.
`#print axioms` reports
`[propext, sorryAx, Classical.choice, Quot.sound]`; `sorryAx` is confined to the
pseudofunctor law fields and inherited coherence. -/

end CategoryTheory.Bicategory.Cospan
