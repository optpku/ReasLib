/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Definition

/-!
# The category of Cartan--Eilenberg resolutions

This leaf bundles a bounded-below source complex with a chosen Cartan--Eilenberg resolution.
The source complex and resolving double complex are then honest functors, so constructions on
resolution maps can be assembled functorially without repeating identity and composition laws.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A bounded-below cochain complex equipped with a chosen Cartan--Eilenberg resolution. -/
@[stacks 015J "category of Cartan-Eilenberg resolutions"]
structure Bundled (A : Type u) [Category.{v} A] [Abelian A] where
  /-- The bounded-below source complex. -/
  base : CochainComplex.Plus A
  /-- The chosen Cartan--Eilenberg resolution of the source. -/
  resolution : CartanEilenbergResolution base

namespace Bundled

end Bundled

end CochainComplex.CartanEilenbergResolution
