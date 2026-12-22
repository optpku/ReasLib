/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.RelationFiniteFibre

/-!
# Fibres of a self-pullback over a point of an algebraic space

The fibre of `|U ×_X U| → |X|` over a point is the preimage of that point under
the composite of a self-pullback projection with the chart morphism. This module
records that fibre, its finiteness, and the equivalent existence of a
monomorphism from the spectrum of a field in the point class whose represented
fibre is a finite nonempty scheme over the field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- There is a monomorphism `Spec(k) ⟶ X` in the class of `x` whose represented
fibre `Spec(k) ×_X U` is a finite nonempty scheme over `k`. -/
def existsMonoFieldValuedFiniteNonemptyFibre {S : Scheme.{u}}
    {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
    IsFinite (fieldValuedPointPullbackSnd φ p) ∧
      Nonempty (fieldValuedPointPullback φ p).left

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` unpacks to a monomorphism from
the spectrum of a field in the class of `x` whose represented fibre is a finite
nonempty scheme over that field. -/
theorem existsMonoFieldValuedFiniteNonemptyFibre_iff {S : Scheme.{u}}
    {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) :
    existsMonoFieldValuedFiniteNonemptyFibre φ x ↔
      ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
        IsFinite (fieldValuedPointPullbackSnd φ p) ∧
          Nonempty (fieldValuedPointPullback φ p).left :=
  Iff.rfl

namespace existsMonoFieldValuedFiniteNonemptyFibre

/-- A monomorphism `Spec(k) ⟶ X` in the class of `x` whose represented fibre is a
finite nonempty scheme over `k` witnesses
`existsMonoFieldValuedFiniteNonemptyFibre`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) {x : Points X} (p : FieldValuedPoint X) [Mono p.hom]
    (hx : Points.mk p = x) (hfin : IsFinite (fieldValuedPointPullbackSnd φ p))
    (hne : Nonempty (fieldValuedPointPullback φ p).left) :
    existsMonoFieldValuedFiniteNonemptyFibre φ x :=
  ⟨p, inferInstance, hx, hfin, hne⟩

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` supplies a monomorphism from
the spectrum of a field in the class of `x` whose represented fibre is a finite
nonempty scheme over that field. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) {x : Points X}
    (h : existsMonoFieldValuedFiniteNonemptyFibre φ x) :
    ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
      IsFinite (fieldValuedPointPullbackSnd φ p) ∧
        Nonempty (fieldValuedPointPullback φ p).left :=
  h

end existsMonoFieldValuedFiniteNonemptyFibre

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsMonoFieldValuedFiniteNonemptyFibre.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X)
    {x : Points X} (h : existsMonoFieldValuedFiniteNonemptyFibre φ x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.1⟩

namespace forallAffineEtaleFiniteAbove

end forallAffineEtaleFiniteAbove

namespace existsEtaleCoverFiniteAbove

end existsEtaleCoverFiniteAbove

/-- There is a monomorphism `Spec(k) ⟶ X` in the class of `x` such that
`Spec(k) ×_X U` is a finite scheme over `k` for every affine étale morphism
`U → X`. -/
def existsMonoFieldValuedFiniteAffineFibres {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
    ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      IsFinite (fieldValuedPointPullbackSnd φ p)

/-- `existsMonoFieldValuedFiniteAffineFibres X x` unpacks to a monomorphism from
the spectrum of a field in the class of `x` whose affine étale fibres are finite
over that field. -/
theorem existsMonoFieldValuedFiniteAffineFibres_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsMonoFieldValuedFiniteAffineFibres X x ↔
      ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
        ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
          IsFinite (fieldValuedPointPullbackSnd φ p) :=
  Iff.rfl

namespace existsMonoFieldValuedFiniteAffineFibres

/-- A monomorphism `Spec(k) ⟶ X` in the class of `x` whose affine étale fibres
are finite over `k` witnesses `existsMonoFieldValuedFiniteAffineFibres`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [Mono p.hom] (hx : Points.mk p = x)
    (hfin : ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      IsFinite (fieldValuedPointPullbackSnd φ p)) :
    existsMonoFieldValuedFiniteAffineFibres X x :=
  ⟨p, inferInstance, hx, hfin⟩

/-- `existsMonoFieldValuedFiniteAffineFibres X x` supplies a monomorphism from
the spectrum of a field in the class of `x` whose affine étale fibres are finite
over that field. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsMonoFieldValuedFiniteAffineFibres X x) :
    ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
      ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
        IsFinite (fieldValuedPointPullbackSnd φ p) :=
  h

end existsMonoFieldValuedFiniteAffineFibres

/-- `existsMonoFieldValuedFiniteAffineFibres X x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsMonoFieldValuedFiniteAffineFibres.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsMonoFieldValuedFiniteAffineFibres X x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.1⟩

/-- There is a quasi-compact monomorphism from the spectrum of a field in the
equivalence class of `x`. -/
def existsQuasiCompactMonoFieldValuedPoint {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x

/-- `existsQuasiCompactMonoFieldValuedPoint X x` unpacks to a quasi-compact
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactMonoFieldValuedPoint X x ↔
      ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x :=
  Iff.rfl

namespace existsQuasiCompactMonoFieldValuedPoint

/-- A quasi-compact monomorphism `Spec(k) ⟶ X` in the class of `x` witnesses
`existsQuasiCompactMonoFieldValuedPoint`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [QuasiCompact p.hom] [Mono p.hom]
    (hx : Points.mk p = x) : existsQuasiCompactMonoFieldValuedPoint X x :=
  ⟨p, inferInstance, inferInstance, hx⟩

/-- `existsQuasiCompactMonoFieldValuedPoint X x` supplies a quasi-compact
monomorphism from the spectrum of a field in the class of `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x :=
  h

end existsQuasiCompactMonoFieldValuedPoint

/-- `existsQuasiCompactMonoFieldValuedPoint X x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.2.1, hp.2.2⟩

/-- There is a quasi-compact morphism from the spectrum of a field in the
equivalence class of `x`. -/
def existsQuasiCompactFieldValuedPoint {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x

/-- `existsQuasiCompactFieldValuedPoint X x` unpacks to a quasi-compact morphism
from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactFieldValuedPoint_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactFieldValuedPoint X x ↔
      ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x :=
  Iff.rfl

namespace existsQuasiCompactFieldValuedPoint

/-- A quasi-compact morphism `Spec(k) ⟶ X` in the class of `x` witnesses
`existsQuasiCompactFieldValuedPoint`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [QuasiCompact p.hom] (hx : Points.mk p = x) :
    existsQuasiCompactFieldValuedPoint X x :=
  ⟨p, inferInstance, hx⟩

/-- `existsQuasiCompactFieldValuedPoint X x` supplies a quasi-compact morphism
from the spectrum of a field in the class of `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactFieldValuedPoint X x) :
    ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x :=
  h

end existsQuasiCompactFieldValuedPoint

/-- `existsQuasiCompactMonoFieldValuedPoint X x` implies existence of a
quasi-compact field-valued point in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint.existsQuasiCompactFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    existsQuasiCompactFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.2⟩

/-- Every field-valued point in the class of `x` is a quasi-compact morphism. -/
def forallFieldValuedPointQuasiCompact {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom

/-- `forallFieldValuedPointQuasiCompact X x` unpacks to quasi-compactness of every
field-valued point in the class of `x`. -/
theorem forallFieldValuedPointQuasiCompact_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    forallFieldValuedPointQuasiCompact X x ↔
      ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom :=
  Iff.rfl

namespace forallFieldValuedPointQuasiCompact

/-- A universal quasi-compactness condition on field-valued points in the class of
`x` witnesses `forallFieldValuedPointQuasiCompact`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom) :
    forallFieldValuedPointQuasiCompact X x :=
  h

/-- Under `forallFieldValuedPointQuasiCompact X x`, every field-valued point in
the class of `x` is quasi-compact. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : forallFieldValuedPointQuasiCompact X x) {p : FieldValuedPoint X}
    (hp : Points.mk p = x) : QuasiCompact p.hom :=
  h p hp

end forallFieldValuedPointQuasiCompact

namespace existsMonoFieldValuedFiniteAffineFibres

end existsMonoFieldValuedFiniteAffineFibres

namespace finiteAbove

end finiteAbove

end AlgebraicGeometry.AlgebraicSpace
