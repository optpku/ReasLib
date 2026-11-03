/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.HigherDirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Composition
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment

/-!
# Relative quasi-coherent Leray spectral sequence for algebraic stacks

A pair of quasi-compact quasi-separated morphisms of algebraic stacks yields
a spectral sequence of quasi-coherent modules whose second page consists of
iterated higher direct images and which converges to the higher direct images
of the composite.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
