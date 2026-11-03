/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Rows
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category.IsIso

/-!
# Isomorphism views of Cartan--Eilenberg maps

An isomorphism of resolving double complexes induces isomorphisms on every standard column,
row, bidegree, cycles, image, and homology view.  These instances keep the view API compositional
for comparison and change-of-resolution arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

end CochainComplex.CartanEilenbergResolution.Map
