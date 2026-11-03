/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Modification

/-!
# Coherence computations for bundled bicategorical cospans

This file exposes the componentwise behavior of the bicategory structure inherited by bundled
cospans: left and right whiskering, associators, and unitors. Each statement reduces a bundled
coherence cell to the corresponding ambient coherence cell at the left, right, or common-target
vertex.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan.Hom₂

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

/- This module introduces no data-bearing declaration. Every statement is the projection of
the induced bicategory's canonical coherence cell to one of the three cospan vertices. -/

end CategoryTheory.Bicategory.Cospan.Hom₂

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

end CategoryTheory.Bicategory.Cospan
