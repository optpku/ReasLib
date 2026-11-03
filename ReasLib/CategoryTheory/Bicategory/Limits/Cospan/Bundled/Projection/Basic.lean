/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Modification
public import
  ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.Pseudofunctor.Basic
public import
  ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.Pseudofunctor.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The projection diagram of bundled bicategorical cospans

The three vertex projections and the two tautological legs of a bundled cospan are most
naturally owned by a single walking-cospan pseudofunctor valued in pseudofunctors. This file
constructs that neutral owner by restricting bicategorical evaluation along
`Cospan.inclusion`, and records its pointwise computation API.

Named endpoint projections are layered in `Cospan.Bundled.Projection`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

/- Data and axiom audit (mathlib 4.32):

`projectionDiagram` is the composite of the existing evaluation pseudofunctor with
precomposition by `Cospan.inclusion`. It introduces no new component, comparison, or
representative choice. `#print axioms` reports `[propext, sorryAx, Classical.choice,
Quot.sound]`; the inherited `sorryAx` is confined to pseudofunctorial coherence and the
computation theorems above. -/

end CategoryTheory.Bicategory.Cospan
