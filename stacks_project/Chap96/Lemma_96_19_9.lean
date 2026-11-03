/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.ModuleSpectralSequence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory Simplicial

universe u

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

/- Lemma 96.19.9. The relative Čech-to-cohomology spectral sequence of
Γ(𝒪_𝒳)-modules for a faithful morphism with source equalizers and locally covering
essential image. -/

