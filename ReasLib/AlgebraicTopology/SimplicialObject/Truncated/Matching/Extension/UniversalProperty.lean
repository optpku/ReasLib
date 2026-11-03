/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Representability
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
@stack 0188

# Universal property of one-step matching extensions

A one-step extension packages a right Kan extension whose transported top faces and degeneracies
are the universal maps selected by a representation of matching face families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SimplexCategory.Truncated
open scoped Simplicial SimplexCategory.Truncated

universe v u

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace Extension

end Extension

end CategoryTheory.SimplicialObject.Truncated.matching
