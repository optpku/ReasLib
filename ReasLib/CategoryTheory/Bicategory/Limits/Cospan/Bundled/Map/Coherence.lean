/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Coherence.Computations

/-!
# Coherence computations for mapping bundled bicategorical cospans

This file exposes the identity and composition comparisons of `Cospan.map`. Their underlying
modifications are exactly the canonical walking-cospan comparisons, and their three vertex
components are inherited from the corresponding comparisons of the ambient pseudofunctor.

Functoriality of the construction in the ambient pseudofunctor belongs to a later layer.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u w' v' u'

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']

end CategoryTheory.Bicategory.Cospan
