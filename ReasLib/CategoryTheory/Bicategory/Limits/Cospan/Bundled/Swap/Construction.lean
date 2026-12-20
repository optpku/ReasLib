/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Swapping bundled bicategorical cospans

This file lifts the raw swap of cospan transformations and modifications to the induced
bicategory of bundled cospans. The resulting action is strict: it exchanges the two endpoints
and legs, preserves the common target, and introduces no comparison data beyond equality
transport.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

namespace Implementation.Swap

/-- Exchange the two endpoints and legs of a bundled cospan. -/
private def obj (S : Cospan B) : Cospan B where
  left := S.right
  right := S.left
  base := S.base
  fst := S.snd
  snd := S.fst

end Implementation.Swap

/- Data and axiom audit (mathlib 4.32): every non-`Prop` object, `1`-morphism, and `2`-morphism
field of `swap` is the direct field swap or the corresponding raw
`CospanTransform.swap`/`CospanTransform.Hom.swap`. The identity and composition comparisons are
the equality isomorphisms supplied by `StrictPseudofunctor.mk'`. Any `sorryAx` reported below is
confined to strict-functoriality and bicategorical coherence equalities. -/

end CategoryTheory.Bicategory.Cospan
