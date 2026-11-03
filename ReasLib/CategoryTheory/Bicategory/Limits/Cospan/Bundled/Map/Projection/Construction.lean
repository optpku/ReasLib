/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Projection
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Constructors
import Mathlib.Tactic.CrossRefAttribute

/-!
# Endpoint projections after mapping bundled cospans

Componentwise mapping of bundled cospans commutes with each vertex projection up to a canonical
strong transformation.  All three transformations have identity object components; their
naturality is the standard right-unitor/left-unitor comparison on the corresponding mapped
vertex morphism.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Cospan

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']

namespace Implementation.MapProjection

end Implementation.MapProjection

end CategoryTheory.Bicategory.Cospan
