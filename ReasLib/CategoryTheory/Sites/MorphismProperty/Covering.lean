/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Covering arrows of a Grothendieck topology

An arrow is covering when its singleton family generates a covering sieve.  Packaging this as a
`MorphismProperty` lets relative hypercovering and descent APIs use the ordinary Mathlib closure
interfaces.
-/

@[expose] public section

universe v u

namespace CategoryTheory.GrothendieckTopology

open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- The morphism property of arrows whose singleton families cover for `J`. -/
@[stacks 0GM9 "singleton covering arrows"]
def coveringArrows (J : GrothendieckTopology C) : MorphismProperty C :=
  fun {_ Y} f ↦
    (SemiRepresentableFamily.OverFamily.singleton.{v, u, 0} f).toSieve ∈ J Y

end CategoryTheory.GrothendieckTopology
