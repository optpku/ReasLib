/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.Tactic.CrossRefAttribute

set_option backward.isDefEq.respectTransparency false

/-!
# Residue fields of points of scheme pullbacks

This leaf owns the residue-field comparison maps attached to the prime of a
tensor product of residue fields which represents a point of a scheme fibre
product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {X Y S : Scheme.{u}}
variable {f : X ⟶ S} {g : Y ⟶ S}

namespace SpecOfPoint

/-- The canonical morphism from the residue field of `SpecOfPoint z` to the residue field of
the corresponding point `z` of the scheme pullback. -/
@[stacks 01JT]
noncomputable def residueFieldMap
    (z : (pullback f g : Scheme)) :
    CommRingCat.of (SpecOfPoint z).asIdeal.ResidueField ⟶
      (pullback f g : Scheme).residueField z :=
  CommRingCat.ofHom <|
    ((Ideal.algEquivResidueFieldOfField
        (⊥ : Ideal ((pullback f g : Scheme).residueField z))).symm.toRingHom).comp
      (Ideal.ResidueField.map (SpecOfPoint z).asIdeal
        (⊥ : Ideal ((pullback f g : Scheme).residueField z))
        (ofPointTensor z).hom rfl)

end SpecOfPoint

/-- The residue fields at two points over the same base point are canonically equivalent once
the two residue-field maps from the base are specified to be bijective. -/
noncomputable def residueFieldEquivOfBaseMapBijective
    (f : X ⟶ S) (g : Y ⟶ S) (x : X) (y : Y) (hxy : f x = g y)
    (hx : Function.Bijective (f.residueFieldMap x).hom)
    (hy : Function.Bijective (g.residueFieldMap y).hom) :
    X.residueField x ≃+* Y.residueField y :=
  let ex : S.residueField (f x) ≃+* X.residueField x :=
    RingEquiv.ofBijective (f.residueFieldMap x).hom hx
  let es : S.residueField (f x) ≃+* S.residueField (g y) :=
    (S.residueFieldCongr hxy).commRingCatIsoToRingEquiv
  let ey : S.residueField (g y) ≃+* Y.residueField y :=
    RingEquiv.ofBijective (g.residueFieldMap y).hom hy
  ex.symm.trans (es.trans ey)

/-- Evaluation of the tensor product of the two point residue fields in the first residue
field, using the specified identifications with the base residue field. -/
noncomputable def pointTensorEvaluation
    (f : X ⟶ S) (g : Y ⟶ S) (x : X) (y : Y) (hxy : f x = g y)
    (hx : Function.Bijective (f.residueFieldMap x).hom)
    (hy : Function.Bijective (g.residueFieldMap y).hom) :
    (Triplet.mk' x y hxy).tensor ⟶ X.residueField x :=
  pushout.desc (𝟙 _)
    (CommRingCat.ofHom
      (residueFieldEquivOfBaseMapBijective f g x y hxy hx hy).symm.toRingHom)
    (by
      let ex : S.residueField (f x) ≃+* X.residueField x :=
        RingEquiv.ofBijective (f.residueFieldMap x).hom hx
      let es : S.residueField (f x) ≃+* S.residueField (g y) :=
        (S.residueFieldCongr hxy).commRingCatIsoToRingEquiv
      let ey : S.residueField (g y) ≃+* Y.residueField y :=
        RingEquiv.ofBijective (g.residueFieldMap y).hom hy
      ext a
      change ex (es.symm a) = (ex.symm.trans (es.trans ey)).symm (ey a)
      simp)

end AlgebraicGeometry.Scheme.Pullback
