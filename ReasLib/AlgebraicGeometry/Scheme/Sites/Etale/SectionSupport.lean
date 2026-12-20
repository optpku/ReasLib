/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

/-!
# Vanishing and geometric germs on the small étale site

A section of an abelian sheaf over an étale `S`-scheme vanishes on an open subset
when its restriction to the corresponding étale subobject is zero. A geometric
point of the étale scheme determines a point of the small étale site of `S`
and hence a germ of the section in its geometric stalk.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

/-- A section vanishes on an open when its restriction to the corresponding étale subobject is
zero. -/
def vanishesOn (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (W : U.left.Opens) : Prop := by
  let V : S.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
  let i : V ⟶ U := (Scheme.Etale.forgetFullyFaithful S).preimage
    (X := V) (Y := U) (Over.homMk W.ι (by rfl))
  exact F.1.map i.op σ = 0

/-- The small-étale point induced by a geometric point of the underlying scheme of an étale
object. -/
noncomputable def geometricStalkPoint (U : S.Etale)
    (ū : Scheme.GeometricPoint U.left) : (S.smallEtaleTopology).Point :=
  @Scheme.pointSmallEtale S ū.K inferInstance
    (@IsSepClosed.of_isAlgClosed ū.K inferInstance ū.isAlgClosed) (ū.hom ≫ U.hom)

/-- The value of a local section in the geometric stalk determined by a geometric point. -/
noncomputable def geometricGerm (U : S.Etale)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.1.obj (op U)) (ū : Scheme.GeometricPoint U.left) :
    (((geometricStalkPoint U ū).presheafFiber :
      (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).obj F.1 : Type u) :=
  (geometricStalkPoint U ū).toPresheafFiber U
    (Over.homMk ū.hom :
      Over.mk (ū.hom ≫ U.hom) ⟶ (Scheme.Etale.forget S).obj U) F.1 σ

end AlgebraicGeometry.Scheme.Etale

end
