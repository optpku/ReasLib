/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Projection

/-!
# Computations for mapping bundled bicategorical cospans

This file is the projection-level API for `Cospan.map`. The namespaces `map.obj`, `map.hom`,
and `map.map₂` identify its bundled object, `1`-morphism, and `2`-morphism actions with the
canonical componentwise operations from the walking-cospan layer. They expose the five object
fields, five `1`-morphism generators, and three `2`-morphism components.

Identity and composition comparisons are intentionally kept in a separate coherence layer.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']

end CategoryTheory.Bicategory.Cospan
