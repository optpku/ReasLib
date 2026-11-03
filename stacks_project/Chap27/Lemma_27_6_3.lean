/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Equivalence
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace AlgebraicGeometry

/- Complete migration checks for the vector-bundle category and quasicoherent-module API. -/

#check
  (AlgebraicGeometry.Scheme.QCoh :
    ∀ S : AlgebraicGeometry.Scheme.{u}, Type (u + 1))

#check
  (AlgebraicGeometry.Scheme.ConeHom.idOverBase :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (X : AlgebraicGeometry.Scheme.ConeOver S),
      (𝟙 X.C) ≫ X.π = X.π)

#check
  (AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback_id :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (X : AlgebraicGeometry.Scheme.ConeOver S),
      AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback S (𝟙 X.C)
          (AlgebraicGeometry.Scheme.ConeHom.idOverBase S X) =
        𝟙 X.pushforwardGrading.algebra)

#check
  (AlgebraicGeometry.Scheme.ConeHom.idCompatibleWithGrading :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (X : AlgebraicGeometry.Scheme.ConeOver S),
      AlgebraicGeometry.Scheme.coneHomCompatibleWithGrading S (𝟙 X.C)
        (AlgebraicGeometry.Scheme.ConeHom.idOverBase S X))

#check
  (AlgebraicGeometry.Scheme.ConeHom.id :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (X : AlgebraicGeometry.Scheme.ConeOver S),
      AlgebraicGeometry.Scheme.ConeHom S X X)

#check
  (AlgebraicGeometry.Scheme.ConeHom.compOverBase :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y Z : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y)
      (g : AlgebraicGeometry.Scheme.ConeHom S Y Z),
      (f.hom ≫ g.hom) ≫ Z.π = X.π)

#check
  (AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback_comp :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y Z : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y)
      (g : AlgebraicGeometry.Scheme.ConeHom S Y Z),
      AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback S (f.hom ≫ g.hom)
          (AlgebraicGeometry.Scheme.ConeHom.compOverBase S f g) =
        AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback S g.hom g.overBase ≫
          AlgebraicGeometry.Scheme.ConeOver.chosenAlgebraPullback S f.hom f.overBase)

#check
  (AlgebraicGeometry.Scheme.ConeHom.compCompatibleWithGrading :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y Z : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y)
      (g : AlgebraicGeometry.Scheme.ConeHom S Y Z),
      AlgebraicGeometry.Scheme.coneHomCompatibleWithGrading S (f.hom ≫ g.hom)
        (AlgebraicGeometry.Scheme.ConeHom.compOverBase S f g))

#check
  (AlgebraicGeometry.Scheme.ConeHom.comp :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y Z : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y)
      (g : AlgebraicGeometry.Scheme.ConeHom S Y Z),
      AlgebraicGeometry.Scheme.ConeHom S X Z)

#check
  (AlgebraicGeometry.Scheme.ConeHom.ext :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y : AlgebraicGeometry.Scheme.ConeOver S}
      {f g : AlgebraicGeometry.Scheme.ConeHom S X Y},
      f.hom = g.hom → f = g)

#check
  (AlgebraicGeometry.Scheme.ConeHom.id_comp :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y),
      AlgebraicGeometry.Scheme.ConeHom.comp S
          (AlgebraicGeometry.Scheme.ConeHom.id S X) f = f)

#check
  (AlgebraicGeometry.Scheme.ConeHom.comp_id :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {X Y : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S X Y),
      AlgebraicGeometry.Scheme.ConeHom.comp S f
          (AlgebraicGeometry.Scheme.ConeHom.id S Y) = f)

#check
  (AlgebraicGeometry.Scheme.ConeHom.assoc :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {W X Y Z : AlgebraicGeometry.Scheme.ConeOver S}
      (f : AlgebraicGeometry.Scheme.ConeHom S W X)
      (g : AlgebraicGeometry.Scheme.ConeHom S X Y)
      (h : AlgebraicGeometry.Scheme.ConeHom S Y Z),
      AlgebraicGeometry.Scheme.ConeHom.comp S
          (AlgebraicGeometry.Scheme.ConeHom.comp S f g) h =
        AlgebraicGeometry.Scheme.ConeHom.comp S f
          (AlgebraicGeometry.Scheme.ConeHom.comp S g h))

#check
  (AlgebraicGeometry.Scheme.coneCategory :
    ∀ S : AlgebraicGeometry.Scheme.{u},
      CategoryTheory.Category (AlgebraicGeometry.Scheme.ConeOver S))

#check
  (AlgebraicGeometry.Scheme.coneCat :
    ∀ S : AlgebraicGeometry.Scheme.{u}, CategoryTheory.Cat.{u, u + 1})

/- Lemma 27.6.3: the category of vector bundles over `S` is anti-equivalent to the category
of quasicoherent `𝒪_S`-modules. -/

end AlgebraicGeometry
