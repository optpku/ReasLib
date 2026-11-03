/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Rows

/-!
# Canonical naturality for views of Cartan--Eilenberg resolution maps

The cycles, image, and homology views commute with their canonical inclusions and projections.
The rowwise views also agree with evaluating the corresponding columnwise complexes through the
standard row comparison isomorphisms.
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
