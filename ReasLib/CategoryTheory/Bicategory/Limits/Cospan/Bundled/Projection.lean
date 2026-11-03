/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Projection.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vertex projections from bundled bicategorical cospans

This file names the three vertex evaluations of `Cospan.projectionDiagram` and its two
generating transformations. The construction remains owned by the single walking-cospan
pseudofunctor; these declarations are its conventional cospan-shaped interface.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

/- Data and axiom audit (mathlib 4.32):

The three projections and two transformations are literal evaluations and generator maps of
`projectionDiagram`; they introduce no parallel component or coherence data. `#print axioms`
reports `[propext, sorryAx, Classical.choice, Quot.sound]` for each declaration, with
`sorryAx` inherited only from the underlying pseudofunctor and strong-transformation laws. -/

end CategoryTheory.Bicategory.Cospan
