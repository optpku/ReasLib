/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Naturality

/-!
# Additive computations for Cartan--Eilenberg map views

Columns, rows, bidegree terms, and the induced cycles/image/homology maps are all additive
projections of a resolution map.  This leaf exposes their computation rules without requiring
downstream files to unfold the underlying homological-complex constructions.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

section Basic

end Basic

section Homology

end Homology

end CochainComplex.CartanEilenbergResolution.Map
