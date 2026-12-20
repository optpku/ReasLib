/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Local Noetherianity of fibres of algebraic spaces

Residue-field fibres along étale scheme charts are locally Noetherian at a
point exactly when a field-valued representative has locally Noetherian fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The fibre of `f` over the residue-field point of an étale scheme chart of `Y`. -/
def residueFiberOver {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (a : ofOver V ⟶ Y) (v : V.left) : AlgebraicSpace S :=
  fieldFiber f ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)).map a)

/-- `residueFiberOver f a v` is the fibre of `f` over the image of the residue-field
point of `v`. -/
theorem residueFiberOver_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (a : ofOver V ⟶ Y) (v : V.left) :
    residueFiberOver f a v =
      fieldFiber f
        ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)).map a) :=
  rfl

namespace LocallyNoetherianFiber

namespace existsEtale

end existsEtale

namespace forallEtale

end forallEtale

/-- There exists a field-valued point of `Y` representing `y` whose fibre under
`f` is locally Noetherian. -/
def existsField {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (y : Points Y) : Prop :=
  ∃ p : FieldValuedPoint Y, Points.mk p = y ∧ IsLocallyNoetherian (fieldFiber f p)

/-- `existsField f y` unpacks as existence of a field-valued representative of `y`
with locally Noetherian fibre. -/
theorem existsField_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (y : Points Y) :
    existsField f y ↔
      ∃ p : FieldValuedPoint Y,
        Points.mk p = y ∧ IsLocallyNoetherian (fieldFiber f p) :=
  Iff.rfl

namespace existsField

/-- A field-valued representative of `y` with locally Noetherian fibre witnesses
`existsField f y`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {y : Points Y}
    (p : FieldValuedPoint Y) (hp : Points.mk p = y)
    (hN : IsLocallyNoetherian (fieldFiber f p)) : existsField f y :=
  ⟨p, hp, hN⟩

/-- `existsField f y` supplies a field-valued representative of `y` with locally
Noetherian fibre. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {y : Points Y}
    (h : existsField f y) :
    ∃ p : FieldValuedPoint Y, Points.mk p = y ∧ IsLocallyNoetherian (fieldFiber f p) :=
  h

/-- A morphism `Spec(k) ⟶ Y` over `S` representing `y` with locally Noetherian
fibre witnesses `existsField f y`. -/
theorem of_spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {y : Points Y}
    (k : Type u) [Field k] (σ : Spec (.of k) ⟶ S) (g : ofOver (Over.mk σ) ⟶ Y)
    (hp : Points.mk (FieldValuedPoint.of k σ g) = y)
    (hN : IsLocallyNoetherian (fieldFiber f (FieldValuedPoint.of k σ g))) :
    existsField f y :=
  ⟨FieldValuedPoint.of k σ g, hp, hN⟩

end existsField

/-- `existsField f y` is equivalent to existence of a field `k` and a morphism
`Spec(k) ⟶ Y` over `S` representing `y` whose fibre is locally Noetherian. -/
theorem existsField_iff_specField {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (y : Points Y) :
    existsField f y ↔
      ∃ (k : Type u) (_ : Field k) (σ : Spec (.of k) ⟶ S)
        (g : ofOver (Over.mk σ) ⟶ Y),
        Points.mk (FieldValuedPoint.of k σ g) = y ∧
          IsLocallyNoetherian (fieldFiber f (FieldValuedPoint.of k σ g)) :=
  by
    constructor
    · show existsField f y → _
      rintro ⟨p, hp, hN⟩
      exact ⟨p.K, p.field, p.structureHom, p.hom, hp, hN⟩
    · show _ → existsField f y
      rintro ⟨k, hk, σ, g, hp, hN⟩
      exact ⟨FieldValuedPoint.of k σ g, hp, hN⟩

end LocallyNoetherianFiber

open LocallyNoetherianFiber

/-- The fibre of a morphism `f : X ⟶ Y` of algebraic spaces over a point `y` of
`Points Y` is locally Noetherian when some field-valued representative of `y`
has locally Noetherian fibre. -/
@[mk_iff]
class IsLocallyNoetherianFiber {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (y : Points Y) : Prop where
  /-- Some field-valued representative of `y` has locally Noetherian fibre. -/
  existsField : LocallyNoetherianFiber.existsField f y

/-- The fibre of `f` over `y` is locally Noetherian if and only if some
field-valued representative of `y` has locally Noetherian fibre. -/
theorem isLocallyNoetherianFiber_iff_existsField {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (y : Points Y) :
    IsLocallyNoetherianFiber f y ↔ LocallyNoetherianFiber.existsField f y :=
  ⟨fun h ↦ h.existsField, fun h ↦ ⟨h⟩⟩

namespace IsLocallyNoetherianFiber

/-- A field-valued representative with locally Noetherian fibre witnesses that
the fibre of `f` over `y` is locally Noetherian. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {y : Points Y}
    (h : LocallyNoetherianFiber.existsField f y) :
    IsLocallyNoetherianFiber f y :=
  ⟨h⟩

/-- If the fibre of `f` over `y` is locally Noetherian, then some field-valued
representative of `y` has locally Noetherian fibre. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (y : Points Y) [IsLocallyNoetherianFiber f y] :
    LocallyNoetherianFiber.existsField f y :=
  IsLocallyNoetherianFiber.existsField

end IsLocallyNoetherianFiber

/-- A morphism `f : X ⟶ Y` of algebraic spaces has locally Noetherian fibres
when the fibre of `f` over every point of `Points Y` is locally Noetherian. -/
@[mk_iff]
class LocallyNoetherianFibers {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- The fibre of `f` over every point of `Points Y` is locally Noetherian. -/
  fiber : ∀ y : Points Y, IsLocallyNoetherianFiber f y

/-- If the fibres of `f` are locally Noetherian, then the fibre over any point
of the target is locally Noetherian. -/
instance IsLocallyNoetherianFiber.ofFibers {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} [h : LocallyNoetherianFibers f]
    {y : Points Y} : IsLocallyNoetherianFiber f y :=
  h.fiber y

namespace LocallyNoetherianFibers

/-- The identity morphism of an algebraic space has locally Noetherian fibres. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    LocallyNoetherianFibers (𝟙 X) :=
  by
    constructor
    intro y
    refine Quotient.inductionOn y ?_
    intro p
    refine ⟨⟨p, rfl, ?_⟩⟩
    let q := fieldFiberToSpec (𝟙 X) p
    letI : IsIso q := (fieldFiber_isPullback (𝟙 X) p).isIso_snd_of_isIso
    let e₀ : fieldFiber (𝟙 X) p ≅ ofOver p.overObj := asIso q
    let e : (fieldFiber (𝟙 X) p).functorOfPoints ≅ yoneda.obj p.overObj :=
      { hom := e₀.hom
        inv := e₀.inv
        hom_inv_id := e₀.hom_inv_id
        inv_hom_id := e₀.inv_hom_id }
    let j := e.inv
    letI : IsIso j := e.isIso_inv
    letI : AlgebraicGeometry.IsLocallyNoetherian p.overObj.left := by
      change AlgebraicGeometry.IsLocallyNoetherian (Spec (.of p.K))
      have : IsNoetherianRing (CommRingCat.of p.K) := inferInstanceAs (IsNoetherianRing p.K)
      infer_instance
    refine ⟨⟨p.overObj, j, ?_, ?_, inferInstance⟩⟩
    · show (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf j
      refine ⟨Functor.relativelyRepresentable.of_isIso yoneda j, ?_⟩
      intro A B g fst snd h
      have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
      have : IsIso snd := isIso_of_reflects_iso snd yoneda
      have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
      change AlgebraicGeometry.Etale snd.left
      infer_instance
    · show Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) j
      infer_instance

end LocallyNoetherianFibers

end AlgebraicGeometry.AlgebraicSpace
