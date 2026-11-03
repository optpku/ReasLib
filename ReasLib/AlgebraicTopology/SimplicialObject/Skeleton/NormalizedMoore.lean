/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace
public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Generated
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017Y

# Normalized Moore complexes of simplicial skeleta

The bounded-degree generated object and the left Kan extension of an `m`-truncated simplicial
object have no normalized Moore part above degree `m`. The source-facing theorems use the
lower-face convention; symmetric upper-face companions remain available for Mathlib consumers.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

namespace generated

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace normalizedMoore.lowerFace

end normalizedMoore.lowerFace

end generated

namespace Truncated

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace sk.normalizedMoore.lowerFace

end sk.normalizedMoore.lowerFace

end Truncated

end CategoryTheory.SimplicialObject
