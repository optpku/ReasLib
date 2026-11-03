/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Quotient
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LocalEquivalence.Extension

/-! # Quasi-coherent modules on a presentation of an algebraic stack -/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Presentation

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.AlgebraicStack.Presentation
