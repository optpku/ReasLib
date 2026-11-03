/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct

/-!
# Maps from algebraic-space coproducts to small fppf sheaves

Maps from the summands of a small family to an fppf sheaf extend by amalgamating
sections over the open-and-closed pieces of a coproduct section.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {I : Type v} {S : Scheme.{u}} [Small.{u} I]

end AlgebraicGeometry.AlgebraicSpace
