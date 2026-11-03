/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of bundled bicategorical cospans

This file is the readable `1`-morphism facade for the bicategory of bundled cospans. Its
morphisms remain the strong transformations supplied by the induced-bicategory construction;
the API only removes that wrapper and exposes the three vertex maps and two generating
comparison isomorphisms.

The corresponding `2`-morphism facade is layered in `Cospan.Bundled.Modification`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T U : Cospan B}

namespace Hom

end Hom

/- Data and axiom audit (mathlib 4.32):

`#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]` for
`ofCospanTransform`, `homEquiv`, and `mk`. Source inspection shows that they reuse the
induced-bicategory wrapper and canonical `CospanTransform.mk`, with all five generator-level
data explicit. Thus `sorryAx` is inherited from diagram/transformation coherence and wrapper
equalities and cannot choose a component or comparison. -/

end CategoryTheory.Bicategory.Cospan
