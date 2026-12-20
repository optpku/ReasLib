/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented simplicial objects in a slice category

An augmentation `U ⟶ const X` is equivalently a simplicial object of `C / X`.  This file owns
that topology-independent conversion and its degreewise computation API.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Augmented

open Limits Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

/-- The degree-zero map of an augmented simplicial object. -/
@[stacks 01GC "degree-zero augmentation map"]
abbrev zeroMap (A : SimplicialObject.Augmented C) :
    A.left.obj (op ⦋0⦌) ⟶ A.right :=
  A.hom.app (op ⦋0⦌)

section Pullbacks

variable [HasPullbacks C]

end Pullbacks

end CategoryTheory.SimplicialObject.Augmented
