/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Rows

/-!
# Additive rowwise views of Cartan--Eilenberg resolution maps

The maps induced on row cycles, differential images, and homology preserve the additive
operations on resolution maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

private theorem imageMap_ι {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex A c} (φ : C ⟶ D) (i j : ι) :
    HomologicalComplex.imageMap φ i j ≫ image.ι (D.d i j) =
      image.ι (C.d i j) ≫ φ.f j :=
  image.map_ι (Arrow.homMk' (φ.f i) (φ.f j) (φ.comm i j))

end CochainComplex.CartanEilenbergResolution.Map
