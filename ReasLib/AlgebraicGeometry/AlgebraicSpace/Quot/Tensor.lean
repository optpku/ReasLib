/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Quot functors and tensoring with invertible modules

This module gathers the Grothendieck Quot functor of flat, finitely presented
quotients with proper support and the tensor product framework for
quasi-coherent modules on algebraic spaces. It reexports the tensor and unit
comparisons for pullback, which allow a tensor inverse to be pulled back
alongside its module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Quot
