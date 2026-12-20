/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Monoidal.InvertiblePower
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality

/-!
# Integral powers under monoidal functors

For a monoidal functor `F` and an invertible object `L`, `InvertiblePower.objectMapIso`
identifies the image of each integral tensor power of `L` with the corresponding power
of `F.obj L`. The comparison in nonnegative degrees uses the unit and tensor
isomorphisms of `F`. In degree `-1`, transporting the exact pairing for `L` along `F`
identifies the image of its tensor inverse with the chosen inverse of `F.obj L`.
Tensoring this comparison recursively gives the comparisons in all negative degrees.

`InvertiblePower.mapIso` extends the comparison to powers evaluated at a base object
`A`, where evaluation is isomorphic to tensoring `A` on the right by the power.
`InvertiblePower.mapIsoOf` also allows the image of the base to be replaced along
a specified isomorphism. For nonnegative powers, `InvertiblePower.factorIsoNat`
gives the comparison induced by an isomorphism between the invertible factors.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.MonoidalCategory.InvertiblePower

open CategoryTheory
open CategoryTheory.MonoidalCategory

variable {C D : Type u} [Category C] [Category D]
variable [MonoidalCategory C] [MonoidalCategory D]

/-- The nonnegative integral-power comparison induced by an isomorphism of factors. -/
noncomputable def factorIsoNat
    {L L' : C} [isInvertibleObject L] [isInvertibleObject L'] (e : L ≅ L') :
    (n : ℕ) →
      CategoryTheory.MonoidalCategory.InvertiblePower.obj L (n : ℤ) ≅
        CategoryTheory.MonoidalCategory.InvertiblePower.obj L' (n : ℤ)
  | 0 =>
      CategoryTheory.MonoidalCategory.InvertiblePower.zeroIso L ≪≫
        (CategoryTheory.MonoidalCategory.InvertiblePower.zeroIso L').symm
  | n + 1 =>
      (CategoryTheory.MonoidalCategory.InvertiblePower.rightSuccIso L (n : ℤ)).symm ≪≫
        (factorIsoNat e n ⊗ᵢ e) ≪≫
          CategoryTheory.MonoidalCategory.InvertiblePower.rightSuccIso L' (n : ℤ)

/-- The degree-minus-one comparison for the image of an integral power under a monoidal functor. -/
noncomputable def objectMapIsoNegOne
    (F : C ⥤ D) [F.Monoidal] (L : C) [isInvertibleObject L] :
    F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (-1 : ℤ)) ≅
      CategoryTheory.MonoidalCategory.InvertiblePower.obj (F.obj L) (-1 : ℤ) :=
  let pL := ExactPairing.ofTensorInverse
    (InvertiblePower.evaluationIso L) (InvertiblePower.rightEvaluationIso L)
  let pF := ExactPairing.ofTensorInverse
    (InvertiblePower.evaluationIso (F.obj L))
    (InvertiblePower.rightEvaluationIso (F.obj L))
  MonoidalCategory.isInvertibleObject.inverseIso (F.obj L) (pL.map F) ≪≫
    (MonoidalCategory.isInvertibleObject.inverseIso (F.obj L) pF).symm

/-- The nonnegative comparison between an image of an integral power and the power of the image. -/
noncomputable def objectMapIsoNat
    (F : C ⥤ D) [F.Monoidal] (L : C) [isInvertibleObject L] :
    (n : ℕ) →
      F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (n : ℤ)) ≅
        CategoryTheory.MonoidalCategory.InvertiblePower.obj (F.obj L) (n : ℤ)
  | 0 =>
      F.mapIso (CategoryTheory.MonoidalCategory.InvertiblePower.zeroIso L) ≪≫
        (Functor.Monoidal.εIso F).symm ≪≫
          (CategoryTheory.MonoidalCategory.InvertiblePower.zeroIso (F.obj L)).symm
  | n + 1 =>
      (F.mapIso
          (CategoryTheory.MonoidalCategory.InvertiblePower.rightSuccIso L (n : ℤ))).symm ≪≫
        (Functor.Monoidal.μIso F
          (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (n : ℤ)) L).symm ≪≫
          (objectMapIsoNat F L n ⊗ᵢ Iso.refl (F.obj L)) ≪≫
            CategoryTheory.MonoidalCategory.InvertiblePower.rightSuccIso (F.obj L) (n : ℤ)

/-- The negative comparison between an image of an integral power and the power of the image. -/
noncomputable def objectMapIsoNeg
    (F : C ⥤ D) [F.Monoidal] (L : C) [isInvertibleObject L] :
    (n : ℕ) →
      F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (Int.negSucc n)) ≅
        CategoryTheory.MonoidalCategory.InvertiblePower.obj (F.obj L) (Int.negSucc n)
  | 0 => objectMapIsoNegOne F L
  | n + 1 =>
      F.mapIso (CategoryTheory.MonoidalCategory.InvertiblePower.negSuccIso L n) ≪≫
        (Functor.Monoidal.μIso F
          (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (-1 : ℤ))
          (CategoryTheory.MonoidalCategory.InvertiblePower.obj L (Int.negSucc n))).symm ≪≫
          (objectMapIsoNegOne F L ⊗ᵢ
            objectMapIsoNeg F L n) ≪≫
            (CategoryTheory.MonoidalCategory.InvertiblePower.negSuccIso (F.obj L) n).symm

/-- The canonical comparison between the image of an integral power and the integral power of an
image, built from the monoidal unit/tensor comparisons. -/
noncomputable def objectMapIso
    (F : C ⥤ D) [F.Monoidal] (L : C) [isInvertibleObject L] (n : ℤ) :
    F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.obj L n) ≅
      CategoryTheory.MonoidalCategory.InvertiblePower.obj (F.obj L) n :=
  match n with
  | .ofNat n => objectMapIsoNat F L n
  | .negSucc n => objectMapIsoNeg F L n

/-- The monoidal-functor comparison for integral powers evaluated at an arbitrary base object. -/
noncomputable def mapIso
    (F : C ⥤ D) [F.Monoidal] (L A : C) [isInvertibleObject L] (n : ℤ) :
    F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.eval L A n) ≅
      CategoryTheory.MonoidalCategory.InvertiblePower.eval (F.obj L) (F.obj A) n :=
  F.mapIso (CategoryTheory.MonoidalCategory.InvertiblePower.evalTensorIso L A n) ≪≫
    (Functor.Monoidal.μIso F A
      (CategoryTheory.MonoidalCategory.InvertiblePower.obj L n)).symm ≪≫
      (Iso.refl (F.obj A) ⊗ᵢ objectMapIso F L n) ≪≫
        (CategoryTheory.MonoidalCategory.InvertiblePower.evalTensorIso
          (F.obj L) (F.obj A) n).symm

/-- Transport the base object of an integral-power comparison along a specified isomorphism. -/
noncomputable def mapIsoOf
    (F : C ⥤ D) [F.Monoidal] (L U : C) [isInvertibleObject L]
    {V : D} (u : F.obj U ≅ V) (n : ℤ) :
    F.obj (CategoryTheory.MonoidalCategory.InvertiblePower.eval L U n) ≅
      CategoryTheory.MonoidalCategory.InvertiblePower.eval (F.obj L) V n :=
  mapIso F L U n ≪≫
    CategoryTheory.MonoidalCategory.InvertiblePower.evalMapIso (F.obj L) u n

end CategoryTheory.MonoidalCategory.InvertiblePower
