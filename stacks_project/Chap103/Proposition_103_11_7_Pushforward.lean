/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Abelian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.HigherDirectImage

/-! # Quasi-coherent higher-direct-image compatibility checks -/

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open scoped Bicategory

universe u

variable {S : Scheme.{u}}

