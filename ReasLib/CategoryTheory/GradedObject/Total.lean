/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.GradedObject.Instances

/-!
# Exactness of the total functor on graded objects

For a discrete grading type, exactness of the canonical shape-level coproduct functor
`Sigma.functor β : GradedObject β C ⥤ C` is controlled by exactness of the corresponding
coproducts.  A countably infinite grading therefore detects countable `AB4`.  Unlike
`GradedObject.total`, this formulation requires only the coproducts of the grading shape.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.GradedObject

variable (β : Type) (C : Type u) [Category.{v} C] [Abelian C]

end CategoryTheory.GradedObject
