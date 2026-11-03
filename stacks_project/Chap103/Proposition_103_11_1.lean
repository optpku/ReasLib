/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.HigherDirectImage.DeltaFunctor
public import stacks_project.Chap103.Proposition_103_11_1_DirectImage
import StacksCheckRecall

/-! # Pushforward of quasi-coherent modules on algebraic stacks -/

open AlgebraicGeometry CategoryTheory ComposableArrows
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

universe u
variable {S : Scheme.{u}}

/- Proposition 103.11.1: quasi-coherent pullback has the specified direct-image
right adjoint along a quasi-compact quasi-separated morphism of algebraic stacks. -/

/- Proposition 103.11.1: the higher direct images have all the connecting maps
and laws of a cohomological delta-functor. -/

