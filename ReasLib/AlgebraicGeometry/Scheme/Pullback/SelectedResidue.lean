/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue data at a selected point of a scheme pullback

A compatible map of residue fields gives a morphism from `Spec κ(x)` to the
pullback. The selected point is its value at the unique point of this spectrum.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.SelectedResidue

/-- The native residue equivalence for the unique point of a field spectrum. -/
def fieldSpecResidueEquiv (K : Type u) [Field K] :
    (Spec (CommRingCat.of K)).residueField default ≃+* K := by
  letI := (default : Spec (CommRingCat.of K)).isPrime
  exact
    (Scheme.Spec.residueFieldIso (CommRingCat.of K) default).commRingCatIsoToRingEquiv.trans
      (Ideal.algEquivResidueFieldOfField
        ((default : Spec (CommRingCat.of K)).asIdeal)).toRingEquiv.symm

/-- Residue-map composition with explicit transport to a common endpoint. -/
theorem residueFieldMap_of_comp_eq {A B C : Scheme.{u}}
    (r : A ⟶ B) (q : B ⟶ C) (t : A ⟶ C) (e : r ≫ q = t)
    (a : A) (c : C) (hr : q (r a) = c) (ht : t a = c) :
    (C.residueFieldCongr hr).inv ≫ q.residueFieldMap (r a) ≫ r.residueFieldMap a =
      (C.residueFieldCongr ht).inv ≫ t.residueFieldMap a := by
  subst t
  exact congrArg (fun m => (C.residueFieldCongr ht).inv ≫ m)
    (Scheme.residueFieldMap_comp r q a).symm

variable {X S U : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
  (x : X) (n : U) (η : U.residueField n →+* X.residueField x)
  (h : (AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) ≫
      U.fromSpecResidueField n) ≫ g = X.fromSpecResidueField x ≫ f)

/-- The pointed morphism supplied by the given residue homomorphism. -/
def lift : Spec (X.residueField x) ⟶ pullback f g :=
  pullback.lift (X.fromSpecResidueField x)
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) ≫ U.fromSpecResidueField n)
    h.symm

/-- The selected lift has the prescribed first component. -/
@[simp]
theorem lift_fst : lift f g x n η h ≫ pullback.fst f g = X.fromSpecResidueField x :=
  pullback.lift_fst _ _ _

/-- The selected lift has the prescribed second component. -/
@[simp]
theorem lift_snd : lift f g x n η h ≫ pullback.snd f g =
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) ≫ U.fromSpecResidueField n :=
  pullback.lift_snd _ _ _

/-- The actual point obtained by evaluating the pointed lift. -/
def point : (pullback f g : Scheme) :=
  lift f g x n η h default

/-- The first projection of the selected point is the input point of `X`. -/
@[simp]
theorem point_fst : pullback.fst f g (point f g x n η h) = x := by
  calc
    pullback.fst f g (point f g x n η h) =
        (lift f g x n η h ≫ pullback.fst f g) default :=
      (Scheme.Hom.comp_apply _ _ _).symm
    _ = X.fromSpecResidueField x default :=
      congrArg (fun k : Spec (X.residueField x) ⟶ X ↦ k default) (lift_fst f g x n η h)
    _ = x := X.fromSpecResidueField_apply x default

/-- The second projection of the selected point is the input point of `U`. -/
@[simp]
theorem point_snd : pullback.snd f g (point f g x n η h) = n := by
  calc
    pullback.snd f g (point f g x n η h) =
        (lift f g x n η h ≫ pullback.snd f g) default :=
      (Scheme.Hom.comp_apply _ _ _).symm
    _ = (AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) ≫
        U.fromSpecResidueField n) default :=
      congrArg (fun k : Spec (X.residueField x) ⟶ U ↦ k default) (lift_snd f g x n η h)
    _ = U.fromSpecResidueField n
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) default) :=
      Scheme.Hom.comp_apply _ _ _
    _ = n := U.fromSpecResidueField_apply n _

/-- The forward residue map comes from the actual lift and the native field-Spec
residue equivalence. -/
def residueForward : (pullback f g).residueField (point f g x n η h) →+*
    X.residueField x :=
  (fieldSpecResidueEquiv (X.residueField x)).toRingHom.comp
    ((lift f g x n η h).residueFieldMap default).hom

/-- The inverse residue map comes from the first projection, after transporting
along its proved point equation. -/
def residueInverse : X.residueField x →+*
    (pullback f g).residueField (point f g x n η h) :=
  ((X.residueFieldCongr (point_fst f g x n η h)).inv ≫
    (pullback.fst f g).residueFieldMap (point f g x n η h)).hom

/-- The canonical residue map from `κ(n)` comes from the second projection,
with transport along its proved point equation. -/
def canonicalMap : U.residueField n →+*
    (pullback f g).residueField (point f g x n η h) :=
  ((U.residueFieldCongr (point_snd f g x n η h)).inv ≫
    (pullback.snd f g).residueFieldMap (point f g x n η h)).hom

end AlgebraicGeometry.Scheme.SelectedResidue
