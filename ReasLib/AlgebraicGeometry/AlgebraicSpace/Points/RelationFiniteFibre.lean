/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Finite self-relation fibres over a point of an algebraic space

The self-relation fibre over a pair of scheme points records both projections of
their étale chart's self-pullback. Its finiteness admits universal étale-chart and
field-valued-point characterizations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsEtaleRelationFiniteFibre

end existsEtaleRelationFiniteFibre

namespace forallEtaleRelationFiniteFibre

end forallEtaleRelationFiniteFibre

/-- There is a field-valued point in the class of `x` whose self-relation projections are
étale and quasi-compact. -/
def existsEtaleQuasiCompactFieldSelfRelation {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Points.mk p = x ∧
    Etale (pullback.fst p.hom p.hom) ∧ QuasiCompact (pullback.fst p.hom p.hom) ∧
      Etale (pullback.snd p.hom p.hom) ∧ QuasiCompact (pullback.snd p.hom p.hom)

namespace existsEtaleQuasiCompactFieldSelfRelation

/-- A field-valued point in the class of `x` with étale quasi-compact self-relation
projections witnesses `existsEtaleQuasiCompactFieldSelfRelation`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) (hx : Points.mk p = x)
    (hfst : Etale (pullback.fst p.hom p.hom) ∧
      QuasiCompact (pullback.fst p.hom p.hom))
    (hsnd : Etale (pullback.snd p.hom p.hom) ∧
      QuasiCompact (pullback.snd p.hom p.hom)) :
    existsEtaleQuasiCompactFieldSelfRelation X x :=
  ⟨p, hx, hfst.1, hfst.2, hsnd.1, hsnd.2⟩

/-- `existsEtaleQuasiCompactFieldSelfRelation X x` supplies a field-valued point in the
class of `x` whose self-relation projections are étale and quasi-compact. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsEtaleQuasiCompactFieldSelfRelation X x) :
    ∃ p : FieldValuedPoint X, Points.mk p = x ∧
      Etale (pullback.fst p.hom p.hom) ∧ QuasiCompact (pullback.fst p.hom p.hom) ∧
        Etale (pullback.snd p.hom p.hom) ∧ QuasiCompact (pullback.snd p.hom p.hom) :=
  h

end existsEtaleQuasiCompactFieldSelfRelation

/-- There is a monomorphism from the spectrum of a field in the equivalence class of
`x`. -/
def existsMonoFieldValuedPoint {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x

namespace existsMonoFieldValuedPoint

/-- A monomorphism `Spec(K) ⟶ X` in the class of `x` witnesses
`existsMonoFieldValuedPoint`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [Mono p.hom] (hx : Points.mk p = x) :
    existsMonoFieldValuedPoint X x :=
  ⟨p, inferInstance, hx⟩

/-- `existsMonoFieldValuedPoint X x` supplies a monomorphism from the spectrum of a field
in the class of `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsMonoFieldValuedPoint X x) :
    ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x :=
  h

end existsMonoFieldValuedPoint

end AlgebraicGeometry.AlgebraicSpace
