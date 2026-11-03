/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback.Coherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.SpaceComparison

/-! # Composition and two-cell coherence for quasi-coherent pullback -/

@[expose] public section
set_option backward.privateInPublic true
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.GroupoidsOver
open CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.QCoh
