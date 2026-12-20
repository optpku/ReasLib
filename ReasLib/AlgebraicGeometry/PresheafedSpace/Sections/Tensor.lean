/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor and pushout comparison maps for sections

The constructions in this file only require a commutative-ring-valued
presheafed space.  Scheme-level names at the end are thin specializations.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PresheafedSpace

/-- The canonical map from the tensor product of sections on two opens to sections on their
intersection, obtained by restricting both factors and multiplying. -/
@[stacks 01KP "tensor-product map to sections on an intersection"]
def sectionTensorToIntersection
    {X : PresheafedSpace.{u} CommRingCat.{u}} (U V : Opens X) :
    CommRingCat.of
        (TensorProduct ℤ (X.presheaf.obj (op U) : Type u)
          (X.presheaf.obj (op V) : Type u)) ⟶
      X.presheaf.obj (op (U ⊓ V)) :=
  CommRingCat.ofHom <|
    (Algebra.TensorProduct.productMap
      (CommRingCat.Hom.hom
        (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)).toIntAlgHom
      (CommRingCat.Hom.hom
        (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)).toIntAlgHom).toRingHom

end AlgebraicGeometry.PresheafedSpace

namespace AlgebraicGeometry.PresheafedSpace.Hom

variable {X S : PresheafedSpace.{u} CommRingCat.{u}}

/-- The map on sections from a target open `W` to a source open `U` contained in its preimage. -/
def appLE (f : X ⟶ S) (W : Opens S) (U : Opens X)
    (hU : U ≤ (Opens.map f.base).obj W) :
    S.presheaf.obj (op W) ⟶ X.presheaf.obj (op U) :=
  f.c.app (op W) ≫ X.presheaf.map (homOfLE hU).op

/-- The canonical quotient from the absolute tensor product over `ℤ` to the relative section
ring pushout over `Γ(S, W)`. -/
noncomputable def sectionTensorToPushout
    (f : X ⟶ S) (U V : Opens X) (W : Opens S)
    (hU : U ≤ (Opens.map f.base).obj W)
    (hV : V ≤ (Opens.map f.base).obj W) :
    CommRingCat.of
        (TensorProduct ℤ (X.presheaf.obj (op U) : Type u)
          (X.presheaf.obj (op V) : Type u)) ⟶
      pushout (f.appLE W U hU) (f.appLE W V hV) :=
  CommRingCat.ofHom <|
    (Algebra.TensorProduct.productMap
      (pushout.inl (f.appLE W U hU) (f.appLE W V hV)).hom.toIntAlgHom
      (pushout.inr (f.appLE W U hU) (f.appLE W V hV)).hom.toIntAlgHom).toRingHom

end AlgebraicGeometry.PresheafedSpace.Hom

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The section tensor-product comparison specialized to a scheme. -/
noncomputable abbrev sectionTensorToIntersection
    (X : Scheme.{u}) (U V : X.Opens) :=
  PresheafedSpace.sectionTensorToIntersection U V

namespace Hom

end Hom
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
