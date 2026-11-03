/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
import StacksCheckRecall

/-!
# Deformation categories

A deformation category is a predeformation category satisfying the Rim-Schlessinger
condition (RS). Morphisms of deformation categories are morphisms of categories over
`ArtinianLocalAlgCat Λ k`.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {G : Type v} [Category.{w} G]

/- Definition 90.16.8: a deformation category is a predeformation category
satisfying (RS), and a morphism of deformation categories is a morphism of
categories over `ArtinianLocalAlgCat Λ k`. -/

/- Morphisms of deformation categories are morphisms of categories over
`ArtinianLocalAlgCat Λ k`. -/

